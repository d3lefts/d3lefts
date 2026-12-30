"""Map exact numeric path IDs in trace output to qualified Lean names."""
import json
import re
import sys
names={0:''}
with open(sys.argv[1],'rb') as f:
    for line in f:
        if line.startswith(b'{"in":'):
            x=json.loads(line); v=x.get('str',x.get('num'))
            part=str(v.get('str',v.get('num')))
            prefix=names[v['pre']]
            names[x['in']]=(prefix+'.' if prefix else '')+part
with open(sys.argv[2]) as f:
    for line in list(f)[1:]:
        ids=[int(i) for i in re.findall(r'\b\d+\b',line)]
        target,*path=ids
        assert path[-1]==target and line.strip().endswith('REACHED')
        print(f'THM target {names[target]} (id={target})')
        for i in path: print(i,names[i])
        print()
