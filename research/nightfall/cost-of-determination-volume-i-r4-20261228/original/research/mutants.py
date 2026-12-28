"""Exercise the actual comparison in chain.py against mutated selectors."""
from pathlib import Path
from contextlib import redirect_stdout
from io import StringIO
import ast
path=Path(__file__).with_name('chain.py')
source=path.read_text()
tests=[node for node in ast.walk(ast.parse(source))
       if isinstance(node,ast.Assert) and ast.unparse(node.test).startswith('L == ')]
assert len(tests)==1
check=compile(ast.Module(body=tests,type_ignores=[]),str(path),'exec')
# Capture the selector matrix at the comparison without changing any entry.
mark=source.splitlines()[tests[0].lineno-1]
instrumented=source.replace(mark,"        save(L)\n"+mark)
out=[]
ns=dict(__file__=str(path),__name__='selector_test',save=lambda L:out.extend(L))
with redirect_stdout(StringIO()):
    exec(compile(instrumented,str(path),'exec'),ns)
    ns['check'](2)
assert len(out)==3 and all(len(row)==13 for row in out)
def accepts(L):
    try:
        exec(check,dict(L=L,expected=({9:1},{8:2,9:1},{6:2,8:4,9:1})))
    except AssertionError:
        return False
    return True
assert accepts(out)
total=outside=0
for i in range(3):
    for j in range(13):
        test=out.copy()
        test[i]=tuple(x+int(k==j) for k,x in enumerate(test[i]))
        assert not accepts(test)
        total+=1
        if j not in (6,8,9):
            assert out[i][j]==0
            outside+=1
assert (total,outside)==(39,30)
print('All 39 one-entry mutations rejected, including all 30 off-column mutations.')
