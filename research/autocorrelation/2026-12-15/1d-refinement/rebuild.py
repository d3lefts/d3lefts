"""Rebuild our 1d witness from Du's witness plus delta.i16le.xz (stdlib only).
Usage: python3 rebuild.py witness_c1d_N13107200.i64le.gz polish_N13107200_1.4512995671365351.i64le"""
import sys, gzip, lzma, array, hashlib
BASE_GZ='57880d6d51710daede051a01c25dc6922d91bb0594ae494ad08622f3223621f5'
OUT='b9bdb0d2bd14186d602d76b41b929155ae1c70057f5811cdb50011858fbe9508'
raw=open(sys.argv[1],'rb').read()
assert hashlib.sha256(raw).hexdigest()==BASE_GZ, 'not Du\'s witness file'
b=array.array('q'); b.frombytes(gzip.decompress(raw))
d=array.array('h'); d.frombytes(lzma.decompress(open('delta.i16le.xz','rb').read()))
assert len(b)==len(d)==13107200 and sys.byteorder=='little'
out=array.array('q',(x+y for x,y in zip(b,d))).tobytes()
assert hashlib.sha256(out).hexdigest()==OUT, 'hash mismatch'
open(sys.argv[2],'wb').write(out); print('ok, sha256', OUT)
