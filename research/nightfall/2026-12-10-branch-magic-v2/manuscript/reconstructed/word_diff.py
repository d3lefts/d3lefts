import sys, re, difflib, subprocess
def words(pdf):
    t=subprocess.run(['pdftotext',pdf,'-'],capture_output=True,text=True).stdout
    t=re.sub(r'-\n(?=[a-z])','',t)          # join hyphenated line breaks
    t=t.replace('ﬁ','fi').replace('ﬂ','fl').replace('ﬀ','ff').replace('ﬃ','ffi')
    t=re.sub(r'BRANCH TO FIND, MAGIC TO HIDE|DEVIN J\. WRIGHT','',t)
    return t.split()
a=words(sys.argv[1]); b=words(sys.argv[2])
sm=difflib.SequenceMatcher(None,a,b,autojunk=False)
n=0
for op,i1,i2,j1,j2 in sm.get_opcodes():
    if op=='equal': continue
    A=' '.join(a[i1:i2]); B=' '.join(b[j1:j2])
    if re.fullmatch(r'\d{1,2}',A.strip()) or re.fullmatch(r'\d{1,2}',B.strip()) : continue
    n+=1
    if n<=int(sys.argv[3]) if len(sys.argv)>3 else True:
        ctx=' '.join(a[max(0,i1-5):i1])
        print(f"[{op}] ...{ctx} || ORIG: {A[:200]} || NEW: {B[:200]}")
print("total diffs",n,"ratio",round(sm.ratio(),5),len(a),len(b))
