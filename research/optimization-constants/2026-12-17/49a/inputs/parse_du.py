import re,sys,json
src=open(sys.argv[1]).read()
def parse_trie(s):
    toks=re.findall(r'\.node|\.empty|\.leaf|\(|\)',s)
    pos=0
    def p():
        nonlocal pos
        t=toks[pos]; pos+=1
        if t=='(':
            r=p(); assert toks[pos]==')'; pos+=1; return r
        if t=='.empty': return ('E',)
        if t=='.leaf': return ('L',)
        if t=='.node':
            a=p(); b=p(); return ('N',a,b)
        raise Exception(t)
    return p()
def words(d,t):
    if t[0]=='E': return []
    if t[0]=='L': return [0] if d==0 else None
    lo=words(d-1,t[1]); hi=words(d-1,t[2])
    return [2*x for x in lo]+[2*x+1 for x in hi]
sys.setrecursionlimit(100000)
E={}
for m in re.finditer(r'def e_(\d+)_(\d+) : BitTrie := (.*)',src):
    i,j=int(m.group(1)),int(m.group(2))
    E[f"{i},{j}"]=sorted(words(15,parse_trie(m.group(3))))
mask=int(re.search(r'allowedMask : ℕ := (\d+)',src).group(1))
allowed=[[i,j,k] for i in range(10) for j in range(10) for k in range(10) if (mask>>((i*10+j)*10+k))&1]
json.dump({"E":E,"allowed":allowed},open(sys.argv[2],'w'))
print(len(E),sum(len(v) for v in E.values()),len(allowed))
