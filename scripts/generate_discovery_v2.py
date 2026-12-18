#!/usr/bin/env python3
"""Generate the discovery journal from existing RSS, and optionally refresh the
optimization snapshot from a clean, explicitly supplied upstream checkout."""
import argparse, json, re, subprocess, html, pathlib, xml.etree.ElementTree as ET
from email.utils import parsedate_to_datetime
ROOT = pathlib.Path(__file__).resolve().parents[1]
DOCS = ROOT / "docs"
def esc(s): return html.escape(str(s), quote=True)
def link(url, label): return f'<a href="{esc(url)}">{esc(label)}</a>'
def snapshot(upstream, date):
    head = subprocess.check_output(["git","-C",str(upstream),"rev-parse","HEAD"],text=True).strip()
    if subprocess.check_output(["git","-C",str(upstream),"status","--porcelain"],text=True).strip(): raise ValueError("upstream tree must be clean")
    rows=[]
    for line in (upstream/"README.md").read_text().splitlines():
        m=re.match(r"\| \[([^]]+)\]\([^)]*/constants/([^/.]+)\.html\) \| (.*?) \| (.*?) \| (.*?) \|",line)
        if not m: continue
        _, ident, title, lower, upper=m.groups()
        src=upstream/"constants"/f"{ident}.md"
        if not src.exists() or not re.search(r"\[NW2026[^\]]*\]",src.read_text()): continue
        rows.append(dict(id=ident,title=title,lower=lower,upper=upper))
    if not rows: raise ValueError("no attributed rows")
    return {"schema":"nightfall.optimization-snapshot.v1","as_of":date,"upstream_commit":head,"selection":"Rows whose constant page contains an NW2026 reference; bounds are upstream's table values, not attribution of either endpoint.","rows":rows}

def page(title, slug, desc, body):
    nav=[("index.html","Research"),("mathematical-results.html","Discoveries"),("optimization-frontier.html","Frontier"),("discovery-journal.html","Journal"),("constellation.html","Connections"),("evidence-atlas.html","Evidence")]
    items="".join(f'<a href="{p}"'+(' aria-current="page"' if p==slug else '')+f'>{label}</a>' for p,label in nav)
    return f'''<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="description" content="{esc(desc)}"><meta name="theme-color" content="#101727"><title>{esc(title)} — NIGHTFALL</title>
<link rel="canonical" href="https://d3lefts.github.io/d3lefts/{slug}"><link rel="icon" href="favicon.svg" type="image/svg+xml">
<link rel="stylesheet" href="site.css"><link rel="stylesheet" href="ethereal-theme.css"><link rel="stylesheet" href="two-skies.css"><link rel="stylesheet" href="publications.css"><link rel="stylesheet" href="discovery-v2.css">
<script src="site.js" defer></script><script src="ethereal-theme.js" defer></script><script src="discovery-v2.js" defer></script></head>
<body><a class="skip" href="#main">Skip to content</a><div class="topline"></div><header class="header"><div class="wrap header-inner"><a class="brand" href="index.html"><span class="mark" aria-hidden="true">N∕F</span><span class="brand-copy">NIGHTFALL <span>RESEARCH / DISCOVERY</span></span></a><button class="menu-toggle" id="menu-button" type="button" aria-label="Toggle navigation" aria-expanded="false" aria-controls="site-nav">MENU +</button><nav class="nav" id="site-nav" aria-label="Primary navigation">{items}</nav></div></header>
<main class="wrap dv-main" id="main">{body}</main>
<footer class="footer"><div class="wrap footer-bottom"><span>© 2026 Devin J. Wright · NIGHTFALL</span><span><a href="publications.html">Papers</a> · <a href="review.html">Independent review</a></span></div></footer></body></html>
'''
def math_source(x):
    # Render plain source notation verbatim; no lossy conversion or floating point.
    return esc(x).replace("\\*","*").replace("$","")
def frontier(d):
    base="https://github.com/teorth/optimizationproblems/blob/"+d["upstream_commit"]+"/"
    rows=[]
    for r in d["rows"]:
        ident=r["id"]
        rows.append(f'<article class="dv-record" data-discovery-item><div class="dv-record-title"><span class="dv-meta">{esc(ident)}</span><h2>{math_source(r["title"])}</h2>{link(base+"constants/"+ident+".md","Pinned source and references")}</div><dl class="dv-bounds"><div><dt>Lower bound</dt><dd>{math_source(r["lower"])}</dd></div><div><dt>Upper bound</dt><dd>{math_source(r["upper"])}</dd></div></dl><div class="dv-current">{link("https://teorth.github.io/optimizationproblems/constants/"+ident+".html","Current upstream row")}</div></article>')
    return page("Optimization frontier","optimization-frontier.html","A dated, source-linked view of optimization constants with NIGHTFALL contributions.",f'''
<section class="dv-hero"><p class="dv-meta">EXTREMAL MATHEMATICS · {esc(d["as_of"])}</p><h1>The optimization <em>frontier.</em></h1><p class="dv-lead">Explore the remaining gaps in problems to which NIGHTFALL has contributed. Each row leads to its mathematical definition, bounds, and evidence in the upstream project.</p><div class="nf-pub-links">{link(base+"README.md","Pinned upstream table")} {link("https://teorth.github.io/optimizationproblems/","Current upstream table")} {link("https://github.com/d3lefts/d3lefts/tree/main/research/optimization-constants","NIGHTFALL replay archive")}</div></section>
<aside class="dv-scope"><h2>How to read this snapshot</h2><p>{esc(d["selection"])} Asterisks retain upstream's minimally verified status; parentheses retain its distinction between established and provisional bounds. The original mathematical notation is preserved. Inclusion is not a claim that NIGHTFALL currently leads the row, that the gap is closed, or that an independent reviewer certified it.</p><p class="dv-meta">Snapshot: {esc(d["as_of"])} · {link(base+"README.md",d["upstream_commit"][:12])} · {link("optimization-snapshot.json","Machine-readable snapshot")}</p></aside>
<div class="dv-filter" hidden><label for="dv-search">Find a constant or topic</label><input id="dv-search" type="search" placeholder="e.g. 1b, overlap, Ramsey"><button type="button" id="dv-clear">Clear</button><p id="dv-count" role="status" aria-live="polite"></p></div>
<div class="dv-list">{"".join(rows)}</div>
<div class="dv-tail"><h2>From a bound to a mechanism</h2><p>Read the underlying witnesses, compare the lower and upper directions, and identify what would change the feasible representation or certification cost.</p><div class="nf-pub-links">{link("atlas.html#pathways","Explore mechanisms")} {link("constellation.html","Constellation graph")} {link("evidence-atlas.html","Inspect evidence")} {link("frontier.html","Open problem dispatch")}</div></div>''')
def journal():
    records=[]
    for item in ET.parse(DOCS/"research-feed.xml").findall("./channel/item"):
        date=parsedate_to_datetime(item.findtext("pubDate")).date().isoformat()
        url=item.findtext("link")
        prefix="https://d3lefts.github.io/d3lefts/"
        if url.startswith(prefix): url=url[len(prefix):]
        records.append((date,item.findtext("category"),item.findtext("title"),item.findtext("description"),url,"Read source",None))
    # Separate archive milestones from published preprints / Lean receipts.
    for ident,title,desc in [
        ("86a","Schur–Siegel–Smyth trace bound","Archived certificate reports an upper bound 1.80546178586025817… under Smith’s sufficiency criterion. See the exact fraction, conditions, attribution and replay."),
        ("13b","Convex universal cover refinement","Archived parameter refinement reports C₁₃ᵦ < 0.844083153299407; source includes proof and checker diffs, credit and review disclosure."),
        ("1a","Autoconvolution witness refinement","Archived nonnegative step-function witness reports C₁ₐ ≤ 1.502664613332934035, rounded upward from its exact rational score.")]:
        records.append(("2026-12-17","Archived construction / reported replay",title,desc,"https://github.com/d3lefts/d3lefts/blob/main/research/optimization-constants/2026-12-17/"+ident+"/README.md","Read witness and replay",None))
    # Historical correction, failure, and evidence events from the same registry
    # as the original passports. This does not create a second event store.
    events=json.loads(subprocess.check_output(["node",str(ROOT/"scripts/generate_mechanism_paths.cjs"),"--journal-events"],text=True))
    for e in events:
        records.append((e["date"],"Historical passport / "+e["kind"].replace("-"," "),e["title"],e["detail"],e["url"],"Original event source",e["claimId"]))
    records.sort(key=lambda r:r[0],reverse=True)
    entries=''.join(f'<article class="dv-journal-entry" data-discovery-item><time datetime="{esc(date)}">{esc(date)}</time><div><p class="dv-meta">{esc(status)}</p><h2>{esc(title)}</h2><p>{esc(desc)}</p>{link(url,label)}{(" · "+link("passport.html?claim="+claim,"Original Proof Passport")) if claim else ""}</div></article>' for date,status,title,desc,url,label,claim in records)
    return page("Discovery journal","discovery-journal.html","Dated source-linked NIGHTFALL research milestones, with evidence status retained.",f'''
<section class="dv-hero"><p class="dv-meta">RESEARCH JOURNAL</p><h1>Discovery <em>in motion.</em></h1><p class="dv-lead">Follow selected advances, proof checkpoints and exact constructions, with the distinction between a research candidate, a preprint, a checked endpoint and an independently reviewed theorem intact.</p><div class="nf-pub-links">{link("research-feed.xml","Subscribe to the existing RSS feed")} {link("recent-research.html","Claim-level research ledger")} {link("publications.html","All publications")}</div></section>
<aside class="dv-scope"><h2>Editorial scope</h2><p>Selection from the existing generated research feed, dated optimization archive entries and original historical passport events (including scope corrections and negative results). Historical descriptions retain their stated scope; the archive entries are not newly audited by this page. This is not a comprehensive announcement feed or a novelty ledger.</p></aside>
<div class="dv-filter" hidden><label for="dv-search">Search journal</label><input id="dv-search" type="search" placeholder="e.g. Lean, phase, optimization"><button type="button" id="dv-clear">Clear</button><p id="dv-count" role="status" aria-live="polite"></p></div>
<div class="dv-list">{entries}</div>
<div class="dv-tail"><h2>Investigate the evidence</h2><div class="nf-pub-links">{link("evidence-atlas.html","Evidence atlas")} {link("theory.html","Theory atlas")} {link("atlas.html#pathways","Explore related mechanisms and discovery passports")} {link("review.html","Independent criticism")}</div></div>''')
def main():
    p=argparse.ArgumentParser()
    p.add_argument("--upstream",type=pathlib.Path)
    p.add_argument("--date")
    p.add_argument("--check",action="store_true")
    a=p.parse_args()
    f=DOCS/"optimization-snapshot.json"
    if a.upstream:
        if a.check or not a.date: p.error("--upstream requires --date and cannot be used with --check")
        f.write_text(json.dumps(snapshot(a.upstream,a.date),ensure_ascii=False,indent=2)+"\n")
    data=json.loads(f.read_text())
    outputs={"optimization-frontier.html":frontier(data),"discovery-journal.html":journal()}
    for name, content in outputs.items():
        if a.check:
            if (DOCS/name).read_text()!=content: raise SystemExit("Stale generated "+name)
        else: (DOCS/name).write_text(content)
    print(f"Discovery views: {len(data['rows'])} source-linked optimization rows; journal generated from existing feed.")
if __name__=="__main__": main()
