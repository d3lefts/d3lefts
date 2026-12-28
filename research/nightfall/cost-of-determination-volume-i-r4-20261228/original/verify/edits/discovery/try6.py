from order import *
import subprocess
import sys
from pathlib import Path
def task(w,deg,bin,mode=''):
 a=f'../tmp/m6_{w}_{deg}'
 m=open('forms.py').read().split("if __name__")[0].replace("(-sum(ip[0]),ip[0],ip[1])","(-len(ip[1]),tuple(-x for x in ip[1]),ip[0])").replace("for idx,r in tensors(d,cap):","for idx,r in sorted(tensors(d,cap),key=lambda ir:(sum(sum(v)for v in next(iter(ir[1]))),len(ir[1]))):")
 m=m.replace('for p in parts(sum(I)-wt)]','for p in parts(sum(I)-wt) if len(p)<=DEG]').replace("for p in parts(sum(k)-wt):","for p in parts(sum(k)-wt):\n     if len(p)>DEG:continue")
 e={'DEG':deg};exec(m,e)
 if not Path(a).exists():e["write"](6,2,w,a)
 return subprocess.run(['./'+bin]+([mode] if mode else []),stdin=open(a),stdout=open(a+'.out','w'),stderr=open(a+'.log','w'))
if __name__=='__main__':task(int(argv[1]),int(argv[2]),argv[3],*argv[4:])
