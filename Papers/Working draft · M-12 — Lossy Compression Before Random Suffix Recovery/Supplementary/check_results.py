"""Independent finite checks and numerical convergence checks.

Run from the project root: python3 verification/check_results.py
These checks supplement the proofs; they do not certify all blocklengths.
"""
from pathlib import Path
import json
import platform
import numpy as np
import scipy
from scipy.optimize import minimize
from numerics import (distortion, h2, quadrature, survival, missing_density,
                      weighted_allocation, walk_values)

ROOT = Path(__file__).resolve().parents[1]
report = {'python': platform.python_version(), 'numpy': np.__version__,
          'scipy': scipy.__version__}


def spectral(b, theta, T):
    k = np.arange(b)
    alpha = (2 * k + 1) * np.pi / (2 * b + 1)
    lam = 1 - theta + theta * np.cos(alpha)
    c = 2 * (-1.0)**k * np.cos(alpha / 2)**2 / ((2 * b + 1) * np.sin(alpha / 2))
    return float(c @ (lam**T))


def matrix_survival(b, theta, T):
    K = np.eye(b) * (1 - theta)
    K[0, 0] += theta / 2
    for j in range(b - 1):
        K[j, j + 1] = K[j + 1, j] = theta / 2
    return float(np.linalg.matrix_power(K, T)[0].sum())


errors = [abs(spectral(b, theta, T) - matrix_survival(b, theta, T))
          for b in range(1, 21) for theta in (0.1, 0.5, 1.0)
          for T in (0, 1, 2, 3, 17, 64, 123)]
assert max(errors) < 1e-11
report['spectral_vs_matrix'] = {'cases': len(errors), 'max_abs_error': max(errors)}

scaling = []
for theta in (0.2, 1.0):
    for N in (32, 64, 128, 256):
        b, T = 3 * N // 4, round(0.25 * N * N / theta)
        scaling.append({'theta': theta, 'N': N,
                        'survival': spectral(b, theta, T),
                        'limit': float(survival(0.25, 0.75))})
report['walk_scaling'] = scaling


def encoder_costs(n):
    """Every binary message map, modulo relabeling the two messages.

    For each map and missing length, exactly count errors of the Bayes
    decoder conditioned on both message and recovered suffix.
    """
    words = ((np.arange(2**n)[:, None] >> np.arange(n - 1, -1, -1)) & 1)
    masks = np.arange(2**(2**n - 1), dtype=np.uint64)
    enc = np.zeros((len(masks), 2**n), dtype=np.int8)
    enc[:, 1:] = ((masks[:, None] >> np.arange(2**n - 1, dtype=np.uint64)) & 1)
    costs = np.zeros((len(masks), n + 1))
    for m in range(1, n + 1):
        suffix = np.arange(2**n) % 2**(n - m)
        for suffix_value in range(2**(n - m)):
            idx = np.flatnonzero(suffix == suffix_value)
            for j in range(m):
                zeros = idx[words[idx, j] == 0]
                ones = idx[words[idx, j] == 1]
                z1 = enc[:, zeros].sum(axis=1)
                o1 = enc[:, ones].sum(axis=1)
                costs[:, m] += np.minimum(z1, o1) + np.minimum(len(zeros) - z1,
                                                                            len(ones) - o1)
    return words, costs / (n * 2**n)


finite_cases, total_maps = 0, 0
rng = np.random.default_rng(20261106)
finite_witnesses = []
for n in range(1, 5):
    words, costs = encoder_costs(n)
    total_maps += len(costs)
    laws = [rng.dirichlet(np.ones(n + 1)) for _ in range(8)]
    for m in range(1, n + 1):
        law = np.zeros(n + 1)
        law[0], law[m] = 0.63, 0.37
        laws.append(law)
    if n == 2:
        laws.append(np.array([0.0, 0.5, 0.5]))
    for law in laws:
        w = np.array([law[j:].sum() for j in range(1, n + 1)])
        optimum = float(np.min(costs @ law))
        informed = float(np.min(costs, axis=0) @ law)
        # A distinct calculation: exhaust every unordered pair of reproduction
        # words and encode each source word to its closest weighted word.
        fixed = float('inf')
        for a in range(2**n):
            da = (words != words[a]) @ w
            for b in range(a, 2**n):
                db = (words != words[b]) @ w
                fixed = min(fixed, float(np.minimum(da, db).mean() / n))
        bound, _ = weighted_allocation(w, np.full(n, 1 / n), 1 / n)
        assert informed <= optimum + 1e-12
        assert bound <= optimum + 1e-12
        assert optimum <= fixed + 1e-12
        assert fixed <= bound + 0.5 + 1e-12
        if np.count_nonzero(law[1:]) == 1:
            assert abs(fixed - informed) < 1e-12
        if n == 2 and np.allclose(law, [0, 0.5, 0.5]):
            assert abs(optimum - 0.125) < 1e-12
            assert abs(informed - 0.125) < 1e-12
            finite_witnesses.append({'N': n, 's': 1, 'law': law.tolist(),
                                     'prepared': optimum, 'informed': informed})
        finite_cases += 1
report['exhaustive_binary_encoders'] = {'N': [1, 2, 3, 4], 's': 1,
                                      'maps_modulo_label_symmetry': total_maps,
                                      'law_cases': finite_cases,
                                      'witnesses': finite_witnesses}

# Check the two-component allocation against optimization in distortion
# coordinates, rather than another implementation of the multiplier equation.
value, rates = weighted_allocation(np.array([1., .5]), np.array([.5, .5]), .5)
independent = minimize(lambda p: .5*p[0] + .25*p[1], [.06, .19],
                       bounds=[(1e-10, .5)]*2,
                       constraints=[{'type': 'ineq',
                                     'fun': lambda p: .5*h2(p).sum() - .5}],
                       method='SLSQP', options={'ftol': 1e-13, 'maxiter': 1000})
assert independent.success
assert abs(value - independent.fun) < 1e-9
report['two_component_example'] = {'prepared': value,
                                  'informed': float(.5 * distortion(.5)),
                                  'rates': rates.tolist(),
                                  'independent_optimizer_error': abs(value-independent.fun)}

# Fine versus coarse quadrature checks the entire plotted grid, not only
# the one point quoted in the text.  Absolute error is the relevant metric
# because the high-rate tail is many orders below plotting precision.
qerr = 0.0
for rho in np.linspace(0, 1, 151):
    low = np.array(walk_values(float(rho), order=768))
    high = np.array(walk_values(float(rho), order=1536))
    qerr = max(qerr, float(np.max(abs(low - high))))
    assert high[0] >= high[1] - 1e-10
assert qerr < 2e-8
report['quadrature'] = {'orders': [768, 1536], 'grid_points': 151,
                        'max_abs_difference': qerr}

x, mass = quadrature(1536)
positive_mass = float(mass @ missing_density(.25, x))
expected_mass = float(survival(.25, 1.0))
assert abs(positive_mass - expected_mass) < 1e-10
report['density_mass_check'] = {'positive_mass': positive_mass,
                                'survival_at_one': expected_mass,
                                'atom_at_zero': 1-expected_mass}

p, i = walk_values(.25, order=1536)
report['walk_example'] = {'t': .25, 'rho': .25, 'prepared': p,
                          'informed': i, 'gap_percentage_points': 100*(p-i)}
report['epsilon_values'] = {}
for n in [100, 1000, 10000, 1000000]:
    A = np.log2(4 * np.log(np.e * n))
    report['epsilon_values'][str(n)] = min(.5, (2 + np.sqrt(A))/np.sqrt(n)+(np.e*n)**-3)
report['status'] = 'All stated checks passed; computational checks are not a proof certificate.'
(ROOT / 'verification/results.json').write_text(json.dumps(report, indent=2)+'\n')
print(json.dumps(report, indent=2))
