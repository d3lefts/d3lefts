import json,sys
d=json.load(open(sys.argv[1]))
n=max(max(int(x) for x in k.split(',')) for k in d['E'])+1
n=max(n,max(max(t) for t in d['allowed'])+1)
out=[str(n),str(len(d['allowed']))]+[' '.join(map(str,t)) for t in d['allowed']]
out.append(str(len(d['E'])))
for k,v in sorted(d['E'].items(),key=lambda kv:tuple(map(int,kv[0].split(',')))):
    i,j=k.split(','); out.append(f"{i} {j} {len(v)} "+' '.join(map(str,v)))
open(sys.argv[2],'w').write('\n'.join(out)+'\n')
