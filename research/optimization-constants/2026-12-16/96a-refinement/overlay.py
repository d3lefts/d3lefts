import gzip
import json
import hashlib
import pathlib
import sys

root = pathlib.Path(sys.argv[1])
pin = {
 "verify_c96a.py":"64b87ee3e048de0819a73afbe85d27e1cede499798208e125f3b15f498e3af8c",
 "cert_f6_monotone_ckls_0.3384.json.gz":"39ae5ba514db958e2dd53ab98d9682109cb10070de73683daee0621c8bcf93bc",
 "f6_basis_graphs.json.gz":"6ae33dffdedb2f21d28abc1be6a9cbde1daa0b4c0025854c44a5de848a796967",
 "LICENSE":"0fd6a934172b6d0f4ffdd63abf755a74a809e031073bf20e2750e5cedfc90304",
}
for f,h in pin.items():
    assert hashlib.sha256((root/f).read_bytes()).hexdigest()==h, f
certname="cert_f6_monotone_ckls_0.3384.json.gz"
d=json.loads(gzip.decompress((root/certname).read_bytes()))
assert d["c"]==[423,1250]
assert len(d["out_reg_b"])==1429
d["out_reg_b"][162]+=21081833867
d["c"]=[845999,2500000]
(root/"nightfall.json.gz").write_bytes(gzip.compress(json.dumps(d,separators=(",",":")).encode(),mtime=0))
p=(root/"verify_c96a.py").read_text()
needle='        F_num  = [A_int[h] * c_den + B_int[h] * c_num for h in range(nH6)]'
assert p.count(needle)==1
p=p.replace(needle,'''        assert max(B_int) < 0
        all_roots = [Fraction(-a,b) for a,b in zip(A_int,B_int)]
        endpoint = max(all_roots)
        print("EXACT ROOT", c_frac, endpoint, "H", all_roots.index(endpoint))
        if c_frac == Fraction(845999,2500000):
            assert endpoint == Fraction(66173865804778287189,195549479978044559375)
            assert endpoint < Fraction(845999,2500000)
        else:
            assert endpoint == Fraction(22057955268259429063,65183142424486630625)
'''+needle)
(root/"verify_rates.py").write_text(p)
