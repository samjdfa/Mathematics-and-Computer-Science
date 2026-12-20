"""Regenerate the CSV from formulas, then redraw the manuscript figure.

Run: python3 verification/regenerate_curve.py
Absolute values below 1e-12 are stored as zero for plotting; this is not
a claim that an interior-rate theoretical error or gap vanishes.
"""
from pathlib import Path
import subprocess
import sys
import numpy as np
from numerics import walk_values

root = Path(__file__).resolve().parents[1]
rows = []
for rho in np.linspace(0, 1, 151):
    p, i = walk_values(float(rho), order=1536)
    p, i = (0.0 if abs(v) < 1e-12 else v for v in (p, i))
    rows.append([rho, p, i, max(0.0, p - i)])
np.savetxt(root / 'figures/archive_curve.csv', rows, delimiter=',',
           header='memory_rate,prepared_error,informed_error,preparation_gap',
           comments='')
subprocess.run([sys.executable, str(root / 'figures/make_curve.py')], check=True)
print('Regenerated archive_curve.csv and archive_curve.pdf from the formulas.')
