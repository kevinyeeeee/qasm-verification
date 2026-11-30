"""Independent Fourier/density formulas for QftDebug.hs's exact-path output."""
import cmath
import collections
import csv
from pathlib import Path

rows = list(csv.DictReader(Path('/tmp/qft-debug.csv').open()))
errors = collections.defaultdict(float)
traces = collections.defaultdict(complex)
for row in rows:
    n = int(row['n'])
    size = 2 ** n
    a, b, r, s = (int(row[k]) for k in ('input', 'bra', 'output', 'dual'))
    tag = row['variant']
    observed = complex(float(row['re']), float(row['im']))
    expected = cmath.exp(2j * cmath.pi * (a*r - b*s) / size) / size
    if tag == 'crz':
        def phase(value):
            return -cmath.pi * sum(
                ((value >> i) & 1) * (0.5 - 1 / 2 ** (n-i))
                for i in range(n-1)
            )
        expected *= cmath.exp(1j * (phase(r) - phase(s)))
    elif tag == 'spec-raw':
        expected = cmath.exp(2j * cmath.pi * (a*r + b*s) / size)
    errors[n, tag] = max(errors[n, tag], abs(observed - expected))
    if r == s:
        traces[n, tag, a, b] += observed

for key, error in sorted(errors.items()):
    print(f'{key}: maximum entry error {error:.3g}')
    assert error < 1e-10, (key, error)
for n in (2, 3, 4):
    for tag in ('crz', 'cp', 'spec-fixed'):
        for a in (0, 1):
            assert abs(traces[n, tag, a, a] - 1) < 1e-10
    assert abs(traces[n, 'spec-raw', 0, 0] - 2 ** n) < 1e-10
    assert abs(traces[n, 'spec-raw', 1, 1]) < 1e-10
print('All formulas and trace checks passed.')
print('Raw spec trace at n=4: input 0 ->', traces[4, 'spec-raw', 0, 0],
      '; input 1 ->', traces[4, 'spec-raw', 1, 1])
for row in rows:
    if (row['n'], row['input'], row['bra'], row['output'], row['dual']) == ('4', '0', '0', '0', '1'):
        print('n=4, input |0><0|, output density [0,1]:',
              row['variant'], complex(float(row['re']), float(row['im'])))
