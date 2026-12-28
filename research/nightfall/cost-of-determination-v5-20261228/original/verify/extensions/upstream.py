"""Optional source check. Supply a checkout of lsernau/abc-lean at the pinned commit.
This verifies two immutable blobs and the text of the hypotheses used in Section 14.
It does not run the Lean kernel or inspect the transitive import graph.
"""
from pathlib import Path
import hashlib,sys,re
if len(sys.argv)!=2 or not __debug__: raise SystemExit('Usage: python3 upstream.py /path/to/abc-lean')
root=Path(sys.argv[1])
targets={
 'src/New/Corollaries/PowerSum/LowerBound.lean':(
 '0140aa8724ca0b55715c64ee92081958674abfa7',
 ['[WittVanishing.HasSmallInterpolants K]', 'finrank ℚ K ≤ τ t', 'log |(discr K : ℝ)| ≤ A',
  '2 ^ τ (t + 14) * A ≤ n', 'Fintype.card ι ≤ τ.dim t', 'include degree_le discr_le large card_le',
  '∀ i, b i ≠ 0', 'include hb','∀ i j, IsOfFinOrder (b i / b j) → i = j', 'include nondegenerate',
  'theorem dotProduct_pow_ne_zero (ha : a ≠ 0)',
  'τ (t + 5) ^ Fintype.card ι * (1 + absLogHeight a) ≤ A', 'a ⬝ᵥ b ^ n ≠ 0']),
 'src/New/WittVanishing/Range.lean':(
 '266d2e21d9f6e869fae03554906e0093c29e5841',
 ['[NumberField F]', 'instance (priority := low) : HasSmallInterpolants F where'])
}
for name,(want,terms) in targets.items():
    b=(root/name).read_bytes()
    blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\x00'+b).hexdigest()
    assert blob==want,(name,blob,want)
    t=' '.join(b.decode().split())
    for term in terms: assert term in t,term
    assert not re.search(r'\b(?:sorry|admit)\b',t)
    print(name,blob,hashlib.sha256(b).hexdigest(),len(terms),'text fragments')
print('PASS two pinned source files. Static checks only.')

