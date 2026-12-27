"""Paginate the short note from the exact theorem source in the main manuscript."""
from pathlib import Path
s=Path('ratio.tex').read_text()
s=s.replace(r'\sectionstart{VII}{VII. The largest possible decrease}',r'\sectionstart{VII}{Extremal law and proof}')
s=s.replace('By Proposition 6 these are exactly','By the definition on page 1 these are')
s=s.replace('The last inequality is Proposition 6.',r'The last follows by taking $q+1$ labels from each row in $F$ and forming the union.')
s=s.replace(r'\p{9}',r'\p{1}').replace(r', a different experiment from the regional grid on \p{12}','')
s=s.replace(r'Pages 54--55',r'Pages 3--4').replace(r'Pages 56--58',r'Pages 5--7')
s=s.replace(r'VII \quad / \quad ',r'THEOREM 20 \quad / \quad ')
for i in range(53,59):
    s=s.replace(r'\pp{'+str(i)+'}',r'\pp{0'+str(i-51)+'}').replace(r'\p{'+str(i)+'}',r'\p{'+str(i-51)+'}')
Path('NoteBody.tex').write_text(s)
