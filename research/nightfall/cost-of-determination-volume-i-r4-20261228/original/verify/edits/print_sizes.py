from verify_lifts import read
for stem in ('00112','00122','01122','111222','000222'):
    a=read(stem)
    name=''.join(f'x_{i}'+('^'+str(stem.count(i)) if stem.count(i)>1 else '') for i in '012' if i in stem)
    print(r'\texttt{'+stem+'.txt}&$'+name+'$&'+str(len(a))+'&'+str(sum(map(len,a.values())))+'&'+str(a[tuple(map(int,stem))][0])+r'\\')
