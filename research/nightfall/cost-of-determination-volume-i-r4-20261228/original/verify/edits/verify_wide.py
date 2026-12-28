"""Check the two larger integer obstruction identities, including negative controls."""
from verify_lower import audit
from math import comb
from pathlib import Path
import json

def main():
    proofs=json.loads(Path('wide.json').read_text())
    assert [(Q['p'],Q['n'],Q['target']) for Q in proofs]==[(5,12,[0,1,2,3]),(6,14,[0,1,2,3])]
    for Q in proofs:
        assert audit(Q)
        print('PASS',Q['p'],Q['n'],'terms',len(Q['rows']),'points',comb(Q['n']+3,4),flush=True)
        Q['rows'][0][-1]+=1
        assert not audit(Q)
        print('PASS corrupted integer witness rejected')
if __name__=='__main__':main()
