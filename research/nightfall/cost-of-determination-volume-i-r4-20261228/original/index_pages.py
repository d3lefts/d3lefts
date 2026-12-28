"""Rebuild the subject index from the page labels in the current LaTeX build."""
import sys,re
from pathlib import Path
aux=Path(sys.argv[1]).read_text()
pages={k:int(v) for k,v in re.findall(r'\\newlabel\{([^}]+)\}\{\{[^{}]*\}\{(\d+)\}',aux)}
terms=(Path(__file__).resolve().parent/'paper/terms.txt').read_text().splitlines()
assert len(set(s.split('|')[0] for s in terms))==len(terms)
out=[]
for j,cols in enumerate([('ABC','DEFGHI'),('JKLMNOP','QRSTUVWXYZ')]):
 if not j:out += [r'\bookpage{REFERENCE}{Subject index}{bk:index}{INDEX}',r'\noindent\mini{Page numbers lead to definitions, results and examples.}\par\medskip']
 else:out+=[r'\subpage{SUBJECT INDEX}{J through Z}{bk:indexend}{INDEX}']
 for k,letters in enumerate(cols):
  out += [r'\noindent\begin{minipage}[t]{.484\linewidth}\fontsize{10.0}{11.7}\selectfont\raggedright\setlength{\parskip}{.25pt}']
  for letter in letters:
   lines=[s for s in terms if s[0]==letter]
   if not lines:continue
   out+=[r'\par\addvspace{3pt}\textcolor{teal}{\sffamily\bfseries\normalsize '+letter+r'}\par\nobreak']
   for ln in sorted(lines,key=str.lower):
    title,refs=ln.split('|')
    lookup={}
    for lab in refs.split():lookup.setdefault(pages[lab],lab)
    out += [r'\indexline{'+title+'}{'+r', '.join(r'\pageref{'+lookup[pg]+'}' for pg in sorted(lookup))+'}']
  out+=[r'\end{minipage}'+(r'\hfill%' if k==0 else r'\par')]
assert sum(s.startswith(r'\indexline') for s in out)==len(terms)
Path(sys.argv[2]).write_text('\n'.join(out)+'\n')
print(len(terms),'indexed subjects')
