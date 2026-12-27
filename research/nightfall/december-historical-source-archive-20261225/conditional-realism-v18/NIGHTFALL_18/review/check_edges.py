"""Exercise only the supplied protocol function before and after the endpoint fix.
Run with a trusted source tree from the manuscript archive. This script executes
the protocol function from the given source file.
"""
from pathlib import Path
import ast, sys, numpy as np, hashlib
def load(src):
    source=src.read_bytes()
    print("SHA256",hashlib.sha256(source).hexdigest())
    target=next(node for node in ast.parse(source).body if isinstance(node,ast.FunctionDef) and node.name=="protocol")
    env={"np":np}
    exec(compile(ast.Module(body=[target], type_ignores=[]),src.name,'exec'),env)
    return env["protocol"]
def data(fn,a,b):
    with np.errstate(all='raise'):
        try:
            K,_=fn(a,b)
            M=sum(np.outer(np.diag(u),np.diag(u).conj()) for u in K)
            return np.max(abs(M.diagonal()-1)),max(abs(M[0,2]-a),abs(M[0,1]-b))
        except (FloatingPointError,ZeroDivisionError):
            return "division by zero"
for p in sys.argv[1:]:
    fn=load(Path(p))
    digest=hashlib.sha256(Path(p).read_bytes()).hexdigest()
    expect_bad=digest=="06765b6ea1b98735a35a8efebd7af064bba2d4bbf4e57313e5c353aac5b842f1"
    expect_fixed=digest=="a9315b28ddf9bad3cce765a2db7d5b05fb8cb3e1130d0f43db6fdcc201ff38a1"
    for a,b in [(0.,0.),(1.,.6),(-1.,1.),(0.,1j),(.25j,.6+.55j),(.6+.55j,-.25j)]:
        result=data(fn,a,b)
        print((a,b),result)
        if expect_bad:
            assert result=="division by zero" or result[0]>.6
        if expect_fixed:
            assert result!="division by zero" and max(result)<1.e-13, result
