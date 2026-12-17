"""Negative controls: three tampered copies of a certificate that a correct checker must reject.
   python3 -I negctl.py cert.json outdir"""
import json, sys, os
from fractions import Fraction as F
c = json.load(open(sys.argv[1])); out = sys.argv[2]; os.makedirs(out, exist_ok=True)
# 1. declared bound lowered by 1e-15 (must fail the exact T/m test)
t = dict(c); t['bound'] = str(F(c['bound']) - F(1, 10**15)); json.dump(t, open(f'{out}/neg1_bound.json', 'w'))
# 2. weight of the heaviest auxiliary raised by 1% (f must go negative near its roots' neighbours / support)
B = [F(x) for x in c['b']]; j = max(range(len(B)), key=lambda i: B[i] * (len(c['A'][i]) - 1))
t = dict(c); b2 = list(c['b']); b2[j] = str(B[j] * F(101, 100)); t['b'] = b2; json.dump(t, open(f'{out}/neg2_weight.json', 'w'))
# 3. density at the node of largest density lowered by 1% (local mass removed: f drops near it), bound recomputed exactly
e = [F(x) for x in c['edges']]; h = [F(x) for x in c['node_densities']]
k = max(range(len(h)), key=lambda i: h[i]); h[k] = h[k] * F(99, 100)
m = sum((e[i + 1] - e[i]) * (h[i] + h[i + 1]) / 2 for i in range(len(e) - 1))
T = sum((e[i + 1] - e[i]) * (h[i] * (2 * e[i] + e[i + 1]) + h[i + 1] * (e[i] + 2 * e[i + 1])) / 6 for i in range(len(e) - 1))
t = dict(c); t['node_densities'] = [str(x) for x in h]; t['bound'] = str(T / m); t['bound_float'] = float(T / m)
json.dump(t, open(f'{out}/neg3_density.json', 'w'))
print('wrote 3 tampered certificates; heaviest auxiliary index', j, 'densest node', k, float(e[k]))
