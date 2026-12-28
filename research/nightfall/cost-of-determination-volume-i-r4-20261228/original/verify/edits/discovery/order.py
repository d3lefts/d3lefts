import forms
from sys import argv
def compute(d,cap,wt,loc):
 s=open('forms.py').read().split('if __name__')[0].replace("(-sum(ip[0]),ip[0],ip[1])","(-len(ip[1]),tuple(-x for x in ip[1]),ip[0])")
 s=s.replace("for idx,r in tensors(d,cap):","for idx,r in sorted(tensors(d,cap),key=lambda ir:(sum(sum(v)for v in next(iter(ir[1]))),len(ir[1]))):")
 K={};exec(s,K)
 return K["write"](d,cap,wt,loc)
if __name__=='__main__':compute(*map(int,argv[1:4]),argv[4])
