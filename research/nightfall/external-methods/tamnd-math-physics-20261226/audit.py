"""Static coverage audit; never invokes Lean. Pass source paths as arguments or use pinned layout."""
from pathlib import Path
from collections import Counter,defaultdict
import json,re,sys
ROOT=Path(__file__).resolve().parent
D=re.compile(r'^\s*:::\s+(theorem|proposition|lemma|corollary|law|derivation|lean)\s+([^\s{]+)',re.M)

def lexical_lean(text):
 # Mask nested comments and strings, preserving line structure. Heuristic, not a Lean parser.
 out=[];i=0;depth=0;string=False
 while i<len(text):
  if depth:
   if text.startswith('/-',i):depth+=1;out.extend('  ');i+=2;continue
   if text.startswith('-/',i):depth-=1;out.extend('  ');i+=2;continue
   out.append('\n' if text[i]=='\n' else ' ');i+=1;continue
  if string:
   if text[i]=='\\' and i+1<len(text):out.extend('  ');i+=2;continue
   if text[i]=='"':string=False
   out.append('\n' if text[i]=='\n' else ' ');i+=1;continue
  if text.startswith('/-',i):depth=1;out.extend('  ');i+=2;continue
  if text.startswith('--',i):
   j=text.find('\n',i);j=len(text) if j<0 else j;out.extend(' '*(j-i));i=j;continue
  if text[i]=='"':string=True;out.append(' ');i+=1;continue
  out.append(text[i]);i+=1
 return ''.join(out)

def audit(export,handbook,lean):
 x=json.loads(export.read_text());d=x['decls'];keys=defaultdict(list)
 for a in d:keys[a['volume'],a['label']].append(a)
 files={};absent=[];badline=[];source_misses=[]
 for a in d:
  f=lean/a['file'];lab=a['label'];
  if not f.is_file():absent.append(a['name']);continue
  if f not in files:files[f]=f.read_text().splitlines()
  lines=files[f];start,stop=a['lines'];
  if not (1<=start<=stop<=len(lines)):badline.append({'name':a['name'],'lines':a['lines'],'kind':a['kind']});continue
  # The export line range may omit attributes above the declaration.
  window='\n'.join(lines[max(0,start-12):stop]);
  if not re.search(r'@\[book\s+"'+re.escape(lab)+r'"',window):source_misses.append(a['name'])
 prose=[];tied=set();kinds=Counter();md_count=0
 for f in sorted((handbook/'content').rglob('*.md')):
  # Only canonical English content. Volume code is the first directory component.
  rel=f.relative_to(handbook/'content');vol=rel.parts[0].split('-')[0];md_count+=1
  for k,label in D.findall(f.read_text()):
   if k=='lean':tied.add((vol,label));continue
   prose.append((vol,label,k));kinds[k]+=1
 uniq={(v,l) for v,l,k in prose};covered={k for k in uniq if any(a['status']=='proved' and a['kind'] in ('theorem','solution') for a in keys[k])};exists={k for k in uniq if keys[k]};missing=sorted(uniq-exists); without=sorted(uniq-covered)
 escape=Counter();count=0
 for f in sorted(lean.rglob('*.lean')):
  rel=f.relative_to(lean).as_posix()
  if rel.startswith(('Math3/','Physics3/')) or rel in ('Math3.lean','Physics3.lean'):
   count+=1;s=lexical_lean(f.read_text());group='exercise' if '/Exercises/' in rel or rel.endswith('/Exercises.lean') else 'library_or_solution'
   for token in re.findall(r'\b(?:sorry|admit|axiom|opaque|native_decide|implemented_by)\b',s):escape[group,token]+=1
 return {'export_metadata':{k:v for k,v in x.items() if k!='decls'},'decls':len(d),'volumes':len(set(a['volume'] for a in d)),'status':dict(Counter(a['status'] for a in d)),'kind':dict(Counter(a['kind'] for a in d)),'sorry_flags':sum(a['sorry'] for a in d),'incomplete_flags':sum(not a['complete'] for a in d),'axioms':dict(Counter(z for a in d for z in a['axioms'])),'source_files_of_export':len(files),'missing_source_files':absent,'invalid_export_lines':badline,'label_not_near_range_count':len(source_misses),'label_not_near_range_sample':source_misses[:10],'source_lean_files':count,'heuristic_token_counts':{f'{a}:{b}':v for (a,b),v in escape.items()},'english_md_files':md_count,'prose_scan_available':(handbook/'content').exists(),'formal_prose_directives':dict(kinds),'prose_directives_total':len(prose),'unique_prose_labels':len(uniq),'volume_prose_coverage':{v:{'total':sum(k[0]==v for k in uniq),'proved':sum(k[0]==v for k in covered)} for v in sorted({k[0] for k in uniq})},'prose_has_export':len(exists),'prose_has_proved_export':len(covered),'prose_lean_directive':len(uniq&tied),'missing_export_sample':missing[:12],'no_proved_export_sample':without[:12]}
if __name__=='__main__':
 result={}
 for name,export,h,l in [('math3','book.json','handbook','lean_src'),('physics3','physics_book.json','physics_handbook','physics_lean_src'),('physics3_deployed','physics_site_book.json','physics_site_handbook','physics_site_lean_src')]:
  if (ROOT/l).exists(): result[name]=audit(ROOT/export,ROOT/h,ROOT/l)
  else:print(name,'source absent',file=sys.stderr)
 print(json.dumps(result,indent=2,ensure_ascii=False))
