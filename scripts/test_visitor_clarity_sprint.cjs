"use strict";
// Vesper 2026-10-29 visitor-clarity gate. Source-only safeguards complement
// the existing full-site, mobile, reduced-motion and theme browser tests.
const assert=require("node:assert/strict");
const fs=require("node:fs");
const read=path=>fs.readFileSync(path,"utf8");
const home=read("docs/research-overview.html");
const moon=read("docs/new-moon.html");
const about=read("docs/about.html");
const review=read("docs/review.html");
const theme=read("docs/ethereal-theme.js");
const themeTest=read("scripts/test_ethereal_theme.mjs");
const verifier=read("research/nightfall/projects/sidon-finite-30/verify_sidon30_standalone.py");
const witness=read("research/nightfall/projects/sidon-finite-30/witness_30.txt");

assert.ok(fs.existsSync("docs/portfolio.html") && fs.existsSync("docs/resume.html"));
assert.ok(about.includes('href="portfolio.html">Professional background &amp; portfolio'));
assert.ok(home.includes('href="portfolio.html">Professional portfolio &amp; résumé'));
assert.ok(home.includes('href="review.html#start-here">Try an exact finite review'));

assert.ok(theme.includes('nightfall.theme.v1'),"Keep existing storage and page theme key");
assert.ok(theme.includes('active?"NULL FIELD":"NEW MOON"'),"Visible switch names both destinations");
assert.ok(theme.includes("NEW MOON is active. Open NULL FIELD"));
assert.ok(theme.includes("NULL FIELD is active. Open NEW MOON"));
assert.ok(theme.includes("Warm Night palette is active. Switch to Deep Space palette"));
assert.ok(theme.includes("Deep Space palette is active. Switch to Warm Night palette"),"On shared pages the toggle changes appearance, not the research lifecycle");
assert.ok(themeTest.includes('"NULL FIELD"')&&themeTest.includes('"NEW MOON"'),
  "Mobile/desktop route tests use canonical atmosphere names");

// The active cinematic remains source-bound; historical exact objects live in NEW MOON.
for(const id of ['id="nf-scroll-cinema"','id="flagships"','class="nf-opening-overlap"',
                 'class="nf-cinema-record"','class="nf-cinema-record-value"'])
  assert.ok(home.includes(id),"Lost opening or scientific element: "+id);
assert.ok((moon.match(/0\.380856370118/g)||[]).length>=1,
  "Archived Erdős witness value must remain visible in NEW MOON");
assert.ok(moon.includes("131,072")&&moon.includes("EXTERNAL REVIEW OPEN"),
  "Archived witness identity and external review limit survive");
assert.ok(moon.includes("erdos-paper.html")&&moon.includes("evidence.html#public-downloads"),
  "Historical record must link exact source and frozen release");
assert.ok(moon.includes("Global optimality"),
  "Preserve the distinction between a finite witness and the global problem");

// New beginner route is runnable, bounded, and never confuses authorship or
// reproduction with novelty or external mathematical review.
assert.ok(review.includes('id="start-here"')&&review.includes('href="#start-here"'));
assert.ok(review.includes('href="#priority">Advanced theorem-review queue'));
assert.ok(review.includes("verify_sidon30_standalone.py"));
assert.ok(review.includes("witness_30.txt"));
assert.ok(review.includes("weak_sidon_four_point_tests"));
assert.ok(review.includes("three_term_arithmetic_progressions"));
assert.ok(review.includes("PASS, FAIL or INCONCLUSIVE"));
assert.ok(review.includes("The seed and affine construction come from an earlier anonymous reader submission"),
  "Review page must explicitly credit earlier seed and map");
assert.ok(review.includes("5/9 bound is stronger than the finite 17/30 ratio"),
  "Review page must not suggest the fixed witness improves the current asymptotic bound");
assert.ok(review.includes("novelty review"),
  "Endpoint and hypergraph-criticality priority remain open");
assert.ok(verifier.includes("WITNESS_SHA")&&verifier.includes("27405") &&
          verifier.includes("'exact_sidon_number':17"));
assert.ok(witness.includes(",")&&witness.trim().split(",").length===30,
  "Guided review points to real frozen coordinates");
assert.ok(review.includes('id="priority"')&&review.includes('id="submit"')&&
          review.includes('id="sidon"'),"Existing advanced review routes preserved");

// First-impression editorial budget: the new narrative and distinct civic bridge
// justify limited extra copy, but link proliferation is still capped.
const scholarly=home.match(/<!-- nightfall-publications:start -->[\s\S]*?<!-- nightfall-publications:end -->/)?.[0];
const programs=home.match(/<section class="wrap nf-pub-section nf-programs"[\s\S]*?<\/section>/)?.[0];
const portfolio=home.match(/<!-- nightfall-portfolio:start -->[\s\S]*?<!-- nightfall-portfolio:end -->/)?.[0];
assert.ok(scholarly&&programs&&portfolio,"Required scholarly sections");
const legacy=home.replace(scholarly,"").replace(programs,"").replace(portfolio,"");
const editorial=legacy.replace(/<[^>]+>/g," ").replace(/\s+/g," ");
const openingCss=read("docs/home-opening-cinema.css");
assert.ok(editorial.length<=14000,"Homepage exceeded its story-led editorial copy budget");
assert.ok(home.includes('id="nightfall-story"')&&home.includes('id="commonwealth-product"'),"Both distinct narrative destinations must exist");
assert.ok(home.includes('href="#flagships"'),"First-fold route to the three signature results is missing");
for(const id of ["signature-wright","signature-erdos","signature-safety"])
 assert.ok(home.includes('id="'+id+'"'),"Signature research priority was displaced: "+id);
assert.ok(home.indexOf('id="signature-wright"')<home.indexOf('id="signature-erdos"')&&home.indexOf('id="signature-erdos"')<home.indexOf('id="signature-safety"'),"Principal results should lead in stated order");
for(const selector of ["#main>.hero.nf-opening","#nf-scroll-cinema.nf-cinema--still .nf-cinema-stage","#flagships .nf-signature-card"])
 assert.ok(openingCss.includes(selector),"Compact evidence-first layout regression: "+selector);
assert.ok((legacy.match(/<a\b/g)||[]).length<=47,"Keep the legacy navigation compact");
assert.ok((programs.match(/<a\b/g)||[]).length<=7,"Bound new program links");
const hero=home.match(/<section class="hero wrap nf-opening"[\s\S]*?<\/section>/)?.[0];
assert.ok(hero&&hero.includes('href="publications.html">Read the research')&&hero.includes('href="#research-programs">Explore our research programs'),"Clear research CTA destinations");
assert.ok(!/nf-opening-scoreline|nf-hero-guide|nf-hero-proof-key|hero-aside/.test(hero),"Keep competing labels and theorem panel below the hero");

assert.ok(home.includes('href="#first-minute">Start here · one minute'),"First-time visitors require a short evidence guide");
assert.ok(home.includes('id="first-minute"')&&home.includes('id="nf-first-minute-title"'),"Missing accessible first-minute orientation");
console.log("PASS: active NULL FIELD, signature-first evidence and copy budget, archival NEW MOON, exact novice reviewer path");
