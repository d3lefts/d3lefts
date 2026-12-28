from collections import defaultdict,Counter
from pathlib import Path
D=defaultdict(str)
for line in Path('lifts/0123.txt').read_text().splitlines():
    k,m,v=line.split()
    v=int(v)
    text='-' if v<0 else '+' if D[k] else ''
    if abs(v)>1 or m=='-':text+=str(abs(v))
    if m!='-':
        for j,b in Counter(m).items():
            text+='c_{'+str(int(j,16))+'}'
            if b>1:text+='^'+str(b)
    D[k]+=text
s=[r'\texttt{'+k+'}&$'+D[k]+'$' for k in sorted(D)]
a=(len(s)+1)//2
for i in range(a):print(s[i]+'&'+(s[i+a] if i+a<len(s) else '&')+r'\\')
