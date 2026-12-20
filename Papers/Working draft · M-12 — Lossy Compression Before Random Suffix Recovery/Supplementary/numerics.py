"""Numerical evaluation of the paper's limiting formulas.

These are quadrature calculations, not simulations of finite codes.
Python 3 with NumPy and SciPy is required.  No random input is used.
"""
from functools import lru_cache
import numpy as np
from scipy.special import entr, expit, roots_legendre
from scipy.optimize import brentq

LN2 = np.log(2.0)


def h2(p):
    p = np.asarray(p, dtype=float)
    return (entr(p) + entr(1.0 - p)) / LN2


def distortion(rate):
    """Inverse of binary entropy on [0, 1/2], by vectorized bisection."""
    rate = np.asarray(rate, dtype=float)
    target = 1.0 - np.clip(rate, 0, 1)
    lo, hi = np.zeros_like(target), np.full_like(target, 0.5)
    for _ in range(64):
        mid = (lo + hi) / 2
        lower = h2(mid) < target
        lo, hi = np.where(lower, mid, lo), np.where(lower, hi, mid)
    return np.where(rate <= 0, 0.5, np.where(rate >= 1, 0.0, (lo + hi) / 2))


@lru_cache(maxsize=None)
def quadrature(order):
    z, mass = roots_legendre(order)
    return (z + 1) / 2, mass / 2


def log_survival(t, a):
    """Log Brownian interval survival, factoring out its first term.

    For the figure t=1/4 and 0<a<=1, 32 terms are more than sufficient
    in double precision.  A larger number is used for smaller t/a^2.
    """
    a = np.asarray(a, dtype=float)
    c = np.pi**2 * t / (8 * a**2)
    terms = max(32, int(np.ceil(np.sqrt(40 / float(np.min(c))))))
    correction = np.zeros_like(c)
    for k in range(1, terms):
        odd = 2 * k + 1
        correction += (-1)**k * np.exp(-(odd**2 - 1) * c) / odd
    return np.log(4 / np.pi) - c + np.log1p(correction)


def survival(t, a):
    return np.exp(log_survival(t, a))


def missing_density(t, y):
    """Density on 0<y<1; there is also an atom at y=0."""
    a = 1 - np.asarray(y, dtype=float)
    c = np.pi**2 * t / (8 * a**2)
    terms = max(32, int(np.ceil(np.sqrt(40 / float(np.min(c))))))
    out = np.zeros_like(a)
    for k in range(terms):
        odd = 2 * k + 1
        ck = odd**2 * c
        out += (4 / np.pi) * (-1)**k / odd * np.exp(-ck) * (2 * ck / a)
    return out


def weighted_allocation(weights, masses, rho, logweights=None):
    """Return value and rate profile for weighted independent fair bits."""
    weights, masses = np.asarray(weights), np.asarray(masses)
    if logweights is None:
        with np.errstate(divide='ignore'):
            logweights = np.log(weights)
    if rho <= 0:
        return float(masses @ weights / 2), np.zeros_like(weights)
    support = float(masses @ np.isfinite(logweights))
    if rho >= support - 1e-15:
        return 0.0, np.isfinite(logweights).astype(float)

    def profile(logbeta):
        z = np.exp(np.clip(logbeta + logweights + np.log(LN2), -745, 7))
        p = expit(-z)
        return p, np.maximum(0, 1 - h2(p))

    def budget(logbeta):
        return float(masses @ profile(logbeta)[1]) - rho

    right = 8.0
    while budget(right) < 0:
        right *= 2
    logbeta = brentq(budget, -40, right, xtol=1e-12)
    p, rate = profile(logbeta)
    return float(masses @ (weights * p)), rate


def walk_values(rho, t=0.25, order=768):
    x, mass = quadrature(order)
    logs = log_survival(t, 1 - x)
    w = np.exp(logs)
    prepared, _ = weighted_allocation(w, mass, rho, logs)
    if rho <= 0:
        informed = float(mass @ w / 2)
    elif rho >= 1:
        informed = 0.0
    else:
        # The atom at zero contributes nothing to J.  Values y<=rho
        # also contribute nothing, so integrate only on (rho,1).
        y = rho + (1 - rho) * x
        informed = float((1 - rho) * mass @
                         (y * distortion(rho / y) * missing_density(t, y)))
    return prepared, informed
