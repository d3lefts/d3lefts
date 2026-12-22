"""Build a non-verbatim dependency index from privately held original TeX files."""
import re, sys, json, hashlib
from pathlib import Path
root=Path(sys.argv[1])
out=Path(sys.argv[2])
for vol in ('I','II'):
    p=root/f'Arithmetic-Tensor-Geometry-{vol}.tex'
    raw=p.read_bytes(); s=raw.decode().replace('\r\n','\n')
    chapters=list(re.finditer(r'^\\chapter\{([^\n]+)',s,re.M))
    labels={m.group(1):s.count('\n',0,m.start())+1 for m in re.finditer(r'\\label\{([^}]+)\}',s)}
    bib={m.group(1):s.count('\n',0,m.start())+1 for m in re.finditer(r'\\bibitem\{([^}]+)\}',s)}
    entries=[]
    for m in re.finditer(r'\\begin\{(theorem|lemma|proposition|corollary)\}(.*?)\\end\{\1\}',s,re.S):
        # Only attach immediately following proof, not prose or later results.
        follow=re.match(r'\s*(?:%[^\n]*\n\s*)*\\begin\{proof\}(.*?)\\end\{proof\}',s[m.end():],re.S)
        proof=follow.group(1) if follow else ''
        body=m.group(2)
        refs=lambda t: sorted(set(re.findall(r'\\(?:ref|eqref|pageref|autoref)\{([^}]+)\}',t)))
        cites=lambda t: sorted({x.strip() for v in re.findall(r'\\cite(?:\[[^\]]*\])?\{([^}]+)\}',t) for x in v.split(',')})
        entries.append(dict(kind=m.group(1),line=s.count('\n',0,m.start())+1,
            chapter=sum(c.start()<m.start() for c in chapters),
            labels=re.findall(r'\\label\{([^}]+)\}',body),
            statement_refs=refs(body),proof_refs=refs(proof),
            citation_keys=cites(body+proof),adjacent_proof=bool(follow)))
    # Label keys and line metadata only; no manuscript prose, formulas, figures.
    data=dict(volume=vol,sha256=hashlib.sha256(raw).hexdigest(),source_lines=len(s.splitlines()),
        entries=entries,label_locations=labels,bibliography_key_locations=bib,
        scope='Lexical direct references, not a complete logical dependency DAG; nested proofs, prose references, macros and nonadjacent proofs can be missed.')
    (out/f'dependencies-{vol}.json').write_text(json.dumps(data,separators=(',',':'),ensure_ascii=False)+'\n')
    print(vol,len(entries),len(labels),sum(e['adjacent_proof'] for e in entries))
