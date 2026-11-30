"use strict";
const fs=require("node:fs"),assert=require("node:assert/strict"),read=p=>fs.readFileSync(p,"utf8");
const reg=JSON.parse(read("papers/publications.json")),csl=JSON.parse(read("docs/publications.csl.json")),bib=read("docs/publications.bib");
assert.equal(csl.length,reg.records.length);
for(const r of reg.records){
 const html=read("docs/publication-"+r.slug+".html"),entry=read("docs/citation-"+r.slug+".bib");
 assert.ok(html.includes('name="citation_title"')&&html.includes('name="citation_author"')&&html.includes('name="citation_abstract_html_url"'));
 assert.ok(html.includes('href="citation-'+r.slug+'.bib" download')&&bib.includes(entry));
 const c=csl.find(c=>c.id===r.id);assert.ok(c&&c.title===r.title);
 assert.equal(c.DOI,r.doi||undefined);
 assert.equal(html.includes('name="citation_doi"'),!!r.doi);
 assert.equal(entry.includes("  doi ="),!!r.doi);
 if(!r.doi&&r.reported_reserved_doi)assert.ok(!entry.includes(r.reported_reserved_doi),"Reserved DOI is not a citation DOI");
 assert.ok(!html.includes('name="citation_pdf_url"'),"No unverified PDF URLs");
}
const problems=JSON.parse(read("papers/open-problems.json")),page=read("docs/open-problems.html");
assert.deepEqual(JSON.parse(read("docs/open-problems.json")),problems);
assert.equal(problems.problems.length,3);
for(const p of problems.problems){assert.ok(page.includes('id="'+p.id+'"'));for(const s of p.sources)assert.ok(page.includes('href="'+s.href+'"'));}
assert.ok(page.includes("not a claim of worldwide priority"));
const rss=read("docs/research-feed.xml"),updates=JSON.parse(read("papers/home-research-updates.json"));
assert.equal((rss.match(/<item>/g)||[]).length,reg.records.length+updates.entries.length);
assert.equal(new Set([...rss.matchAll(/<guid isPermaLink="false">([^<]+)<\/guid>/g)].map(x=>x[1])).size,reg.records.length+updates.entries.length);
assert.ok(rss.includes('Author-side proof candidate')&&rss.includes('Registered preprint'));
for(const p of ["index.html","new-moon.html","publications.html","recent-research.html"])assert.ok(read("docs/"+p).includes('type="application/rss+xml"'));
assert.ok(read("docs/sitemap.xml").includes("/open-problems.html</loc>"));
console.log("PASS scholarly metadata, citation downloads, source-linked questions and status-preserving RSS");
