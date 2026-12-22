"""Portable independent models, not execution of WinRust or Windows APIs."""
from itertools import product, combinations
from collections import defaultdict
from hashlib import sha256
from fractions import Fraction
from pathlib import Path
import json, sys

# Prediction: first-write retention and reverse restoration survive repeated edits,
# but independent per-component journals need conflict ordering.
journal_cases=0
for initial in product(range(3), repeat=3):
    for actions in product(list(product(range(3),range(3))), repeat=3):
        state=list(initial); journal={}
        for k,v in actions:
            journal.setdefault(k,state[k]); state[k]=v
        for k,v in reversed(list(journal.items())): state[k]=v
        assert tuple(state)==initial
        journal_cases+=1
# Two overwrite operations, undo out of order destroys a still-active write.
x=0; a_old=x; x=1; b_old=x; x=2
assert (a_old,b_old,x)==(0,1,2)
x=a_old; assert x!=2
x=b_old; assert x!=0

# Dirty-save model: snapshot is a copy at cursor; any later event remains dirty,
# failure restores dirty flag. Enumerate finite histories and interruptions.
snapshot_cases=0
for initial_dirty, event, failure in product((False,True), repeat=3):
    cursor=5; dirty=initial_dirty; snapshot=None
    if dirty: snapshot=cursor; dirty=False
    if event: cursor+=1; dirty=True
    if failure and snapshot is not None: dirty=True
    assert not event or dirty
    assert not (failure and snapshot is not None) or dirty
    if snapshot is not None: assert snapshot<=cursor
    snapshot_cases+=1

# Independent three-byte membership filter: fold a large power-of-two bitset
# down to a smaller power of two. All true substring hits must survive.
bloom_cases=0
for n in range(1,7):
    for t in map(bytes,product(range(97,100),repeat=n)):
        grams={t[i:i+3] for i in range(len(t)-2)}
        for size in (16,32,64):
            h=lambda g: int.from_bytes(sha256(g).digest()[:4],"little")
            big={h(g)%256 for g in grams}
            small={x%size for x in big}
            for i in range(n):
                for j in range(i+1,n+1):
                    assert all(h(t[k:k+3])%size in small for k in range(i,j-2))
                    bloom_cases+=1

# Version floor versus completion marker: all order combinations.
version_cases=0
for new,recorded,running in product(range(4),(None,0,1,2,3),(None,0,1,2,3)):
    known=[x for x in (recorded,running) if x is not None]
    action="reject" if known and new<max(known) else "skip" if new==(recorded if recorded is not None else running) else "apply"
    if known and new<max(known): assert action=="reject"
    if recorded is not None and running is not None and running>recorded and new==running: assert action=="apply"
    version_cases+=1

# Fiber certificate theorem: enumerate all maps from 4 states to 3 observations.
# Independent brute force encoder existence vs maximum fiber formula.
fiber_cases=0
for obs in product(range(3),repeat=4):
    capacity=max(obs.count(o) for o in set(obs))
    for k in range(1,5):
        exists=False
        for cert in product(range(k),repeat=4):
            if len(set(zip(obs,cert)))==4: exists=True; break
        assert exists==(k>=capacity)
        fiber_cases+=1
# Multi-interface (two requests) with distinct targets: conflict graph coloring.
# All binary observations and targets on three states; exact exhaustive encoding.
graph_cases=0
for o1,o2,t1,t2 in product(list(product(range(2),repeat=3)),repeat=4):
    edges={(i,j) for i,j in combinations(range(3),2)
           if (o1[i]==o1[j] and t1[i]!=t1[j]) or (o2[i]==o2[j] and t2[i]!=t2[j])}
    for k in range(1,4):
        for cert in product(range(k),repeat=3):
            coloring=all(cert[i]!=cert[j] for i,j in edges)
            decodes=all(len({t[i] for i in range(3) if (o[i],cert[i])==pair})==1
                        for o,t in [(o1,t1),(o2,t2)] for pair in set(zip(o,cert)))
            assert coloring==decodes
            graph_cases+=1
# Realize all graphs on 4 labeled states using one two-state collision per edge.
realization_cases=0
pairs=list(combinations(range(4),2))
for mask in range(1<<len(pairs)):
    expected={e for j,e in enumerate(pairs) if mask>>j&1}
    observations=[]
    for a,b in expected:
        obs=list(range(4)); obs[b]=obs[a]; observations.append(obs)
    if not observations: observations=[list(range(4))]
    actual={(a,b) for a,b in pairs if any(o[a]==o[b] for o in observations)}
    assert actual==expected
    assert all(max(o.count(v) for v in set(o))<=2 for o in observations)
    realization_cases+=1
# Synthetic cryptographic test with independent implementation; optional exact pinned
# public signature fixture via path (no fixture copied into NIGHTFALL).
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey,Ed25519PublicKey
from cryptography.exceptions import InvalidSignature
key=Ed25519PrivateKey.generate(); body=b"test manifest"; sig=key.sign(body)
key.public_key().verify(sig,body)
tamper=0
for i in range(len(body)):
    b=bytearray(body);b[i]^=1
    try: key.public_key().verify(sig,b); raise AssertionError("accepted altered bytes")
    except InvalidSignature: tamper+=1
r=dict(journal_cases=journal_cases,snapshot_cases=snapshot_cases,bloom_cases=bloom_cases,
       version_cases=version_cases,fiber_capacity_cases=fiber_cases,
       graph_equivalence_cases=graph_cases,graph_realization_cases=realization_cases,synthetic_signature_tamper_cases=tamper,
       out_of_order_negative_control=True,scope="independent finite models, not upstream Rust or Windows runtime")
if len(sys.argv)>1:
    p=Path(sys.argv[1]); text=(p/'verified.txt').read_bytes()
    key=Ed25519PublicKey.from_public_bytes(bytes.fromhex((p/'update-key.pub').read_text().strip()))
    key.verify(bytes.fromhex((p/'verified.sig').read_text().strip()),text)
    names=[]
    for line in text.decode().splitlines()[1:]:
        digest,name=line.split(" ",1)
        assert sha256((p/name).read_bytes()).hexdigest()==digest
        names.append(name)
    r.update(pinned_mod_manifest_sha256=sha256(text).hexdigest(),pinned_mod_signature_valid=True,
             pinned_mod_payload_hash_matches=names)
print(json.dumps(r,sort_keys=True))
