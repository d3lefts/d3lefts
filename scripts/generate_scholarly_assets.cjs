// Generate scholarly companion assets from existing canonical records. No external fetch or proof run.
const fs=require("node:fs"),path=require("node:path");
const root=path.resolve(__dirname,".."),read=p=>fs.readFileSync(path.join(root,p),"utf8");
const reg=JSON.parse(read("papers/publications.json")),updates=JSON.parse(read("papers/home-research-updates.json")),problems=JSON.parse(read("papers/open-problems.json"));
const origin="https://d3lefts.github.io/d3lefts/",e=s=>String(s).replace(/&/g,"&amp;").replace(/</g,"&lt;").replace(/>/g,"&gt;").replace(/"/g,"&quot;").replace(/'/g,"&#39;");
const xml=s=>e(s).replace(/&#39;/g,"&apos;");
const records=[...reg.records].sort((a,b)=>a.number-b.number);
const file=r=>"publication-"+r.slug+".html",url=r=>r.doi?"https://doi.org/"+r.doi:origin+file(r);
const bib=r=>{
 const esc=s=>String(s).replace(/\\/g,"\\textbackslash{}").replace(/[{}%&#_$]/g,m=>"\\"+m);
 const fields={author:r.author,title:r.title,year:r.date.slice(0,4),month:r.date.slice(5,7),howpublished:"Zenodo preprint",url:url(r),...(r.doi?{doi:r.doi}:{note:"Individual Zenodo identifier not recorded; link is the NIGHTFALL publication page"})};
 return "@misc{"+r.slug+"-"+r.date.slice(0,4)+",\n"+Object.entries(fields).map(([k,v])=>"  "+k+" = {"+esc(v)+"}").join(",\n")+"\n}\n";
};
const csl=r=>({id:r.id,type:"manuscript",title:r.title,author:[{literal:r.author}],issued:{"date-parts":[r.date.split("-").map(Number)]},genre:"Preprint",publisher:"Zenodo",URL:url(r),...(r.doi?{DOI:r.doi}:{note:"Individual Zenodo identifier not recorded"})});
const out={};
for(const r of records)out["docs/citation-"+r.slug+".bib"]=bib(r);
out["docs/publications.bib"]=records.map(bib).join("\n");
out["docs/publications.csl.json"]=JSON.stringify(records.map(csl),null,2)+"\n";
if(problems.schema!=="nightfall.open-problems.v1"||!/^\d{4}-\d{2}-\d{2}$/.test(problems.as_of)||!/^[0-9a-f]{40}$/.test(problems.checkpoint)||!problems.scope)throw Error("Invalid open problems register");
const ids=new Set();
for(const p of problems.problems){
 if(!/^[a-z0-9-]+$/.test(p.id)||ids.has(p.id)||!["title","field","model","question","baseline","target","first_test"].every(k=>typeof p[k]==="string"&&p[k].length))throw Error("Invalid problem "+p.id);
 ids.add(p.id);
 if(!p.sources.length||p.sources.some(s=>!s.label||!/^(https:\/\/github\.com\/d3lefts\/d3lefts\/(?:blob\/[0-9a-f]{40}\/|pull\/\d+$|actions\/runs\/\d+$)|publication-[a-z0-9-]+\.html$)/.test(s.href)))throw Error("Invalid problem source "+p.id);
}
out["docs/open-problems.json"]=JSON.stringify(problems,null,2)+"\n";
const links=ss=>ss.map(s=>'<a href="'+e(s.href)+'">'+e(s.label)+' ↗</a>').join("");
const body=problems.problems.map((p,i)=>'<article class="wrap nf-pub-section nf-open-problem" id="'+e(p.id)+'"><p class="nf-pub-kicker">'+String(i+1).padStart(2,"0")+' / '+e(p.field)+'</p><h2>'+e(p.title)+'.</h2><p class="nf-pub-meta">Open target in the cited research record</p><p class="nf-pub-intro">'+e(p.question)+'</p><dl class="nf-problem-spec">'+[["Model and conventions",p.model],["Established source baseline",p.baseline],["What would count as progress",p.target],["First decisive test",p.first_test]].map(([k,v])=>'<div><dt>'+e(k)+'</dt><dd>'+e(v)+'</dd></div>').join("")+'</dl><div class="nf-pub-links">'+links(p.sources)+'</div></article>').join("\n");
const hero='<section class="wrap nf-pub-hero"><p class="nf-pub-kicker">NIGHTFALL / OPEN QUESTIONS / '+e(problems.as_of)+'</p><h1>Questions worth<br><em>solving.</em></h1><p class="nf-pub-intro">Mathematical research targets with explicit assumptions, established baselines and a route to participation.</p><p>'+e(problems.scope)+'</p><div class="nf-pub-links"><a class="button" href="#'+e(problems.problems[0].id)+'">Explore the questions ↓</a><a href="review.html#submit">Contribute a proof or correction ↗</a><a href="open-problems.json">Machine-readable register ↗</a></div></section>';
const close='<section class="wrap nf-pub-section"><h2>Contribute.</h2><p>Supply the precise statement, hypotheses, immutable source, proof or counterexample, and reproducible checker where applicable. Negative results and sharper prior references are valuable. Credit and scope are preserved.</p><div class="nf-pub-links"><a href="review.html#submit">Review and contribution instructions ↗</a><a href="proof-receipts.html">Inspect original proof receipts ↗</a></div></section>';
// Reuse the publication generator's static shell, keeping all theme/navigation markup.
const template=read("docs/publications.html");
out["docs/open-problems.html"]=template.replace("<title>The NIGHTFALL Papers · NIGHTFALL</title>","<title>Open mathematical problems · NIGHTFALL</title>").replaceAll(origin+"publications.html",origin+"open-problems.html").replace(/<meta name="description" content="[^"]*">/,'<meta name="description" content="Precisely scoped open mathematical questions and source-linked baselines.">').replace(/<meta property="og:title" content="[^"]*">/,'<meta property="og:title" content="Open mathematical problems">').replace(/<meta property="og:description" content="[^"]*">/,'<meta property="og:description" content="Precisely scoped open mathematical questions and source-linked baselines.">').replace('href="publications.html" aria-current="page"','href="publications.html"').replace(/<main id="main">[\s\S]*?<\/main>/,"<main id=\"main\">"+hero+body+close+"</main>");
const items=[...records.map(r=>({id:"preprint:"+r.id,date:r.date,title:r.title,link:origin+file(r),category:"Registered preprint",description:r.summary+" "+r.publication_status})),...updates.entries.map(r=>({id:"research:"+r.url,date:r.date,title:r.title,link:r.url,category:r.status,description:r.summary}))].sort((a,b)=>b.date.localeCompare(a.date)||a.id.localeCompare(b.id));
const date=d=>new Date(d+"T00:00:00Z").toUTCString();
if(new Set(items.map(r=>r.id)).size!==items.length||items.some(r=>!r.date||!r.title||!r.link||!r.category))throw Error("Invalid RSS item");
out["docs/research-feed.xml"]='<?xml version="1.0" encoding="UTF-8"?>\n<rss version="2.0" xmlns:atom="http://www.w3.org/2005/Atom"><channel><title>NIGHTFALL research updates</title><link>'+origin+'</link><description>Dated preprints and selected research updates; original status retained.</description><language>en</language><atom:link href="'+origin+'research-feed.xml" rel="self" type="application/rss+xml"/><lastBuildDate>'+date(items[0].date)+'</lastBuildDate>\n'+items.map(r=>'<item><title>'+xml(r.title)+'</title><link>'+xml(r.link)+'</link><guid isPermaLink="false">'+xml(r.id)+'</guid><pubDate>'+date(r.date)+'</pubDate><category>'+xml(r.category)+'</category><description>'+xml(r.description)+'</description></item>').join("\n")+'\n</channel></rss>\n';
for(const [p,c] of Object.entries(out)){
 if(process.argv.includes("--check")){if(!fs.existsSync(path.join(root,p))||read(p)!==c){console.error("Stale scholarly asset "+p);process.exitCode=1;}}
 else fs.writeFileSync(path.join(root,p),c);
}
