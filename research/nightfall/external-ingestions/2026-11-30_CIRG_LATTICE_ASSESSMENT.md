# External ingestion: CIRG initial lattice-cryptography assessment
Version 1.0 | 2026-11-30 | External result; not a NIGHTFALL discovery

## Provenance and scope
- Primary source consulted: Cryptography Incident Review Group (CIRG), Initial Assessment of Anthropic’s Findings on Lattice Cryptography, 2026-11-30, https://cirg.org/statements/1/
- CIRG reports receiving Anthropic's results on 2026-11-16.
- Linked upstream material: https://github.com/anthropics/formal-math/tree/main/lattices — access failed in this session; manuscript, hypotheses, proof dependencies, licenses and any formal verification receipts were not inspected.
- Evidence level: public preliminary expert assessment, not independent theorem certification. No original theorem or practical security break claimed by NIGHTFALL.

## Findings ledger
1. CIRG reports a quantum asymptotic improvement for certain structured module-lattice problems. Applicability is parameter-regime dependent; the result is not a generic result about arbitrary lattices.
2. CIRG reports no improvement in classical attacks on mainstream lattice cryptosystems and no improvement in quantum attacks on unstructured systems. This is a report of findings, not an impossibility theorem.
3. CIRG assesses the concrete resources for current NIST ML-KEM and ML-DSA parameter sets as vastly above previous attack estimates. The asymptotic scaling regime and deployed parameter scaling are different.
4. CIRG recommends continued PQC migration, supported higher security levels, mathematically diverse hybrids, cryptographic agility, diverse additional standards and responsible collaboration.

## Discovery graph / transferable research methodology
Structured problem family -> explicit representation and parameter regime -> reported quantum complexity separation -> concrete-resource and scope audit -> limitation: no practical compromise demonstrated -> transfer: distinguish theoretical asymptotics, parameter paths, and operational resource models.

NIGHTFALL links (methodological only, not mathematical reductions):
- Papers I and VI: representation-dependent sufficient bounds need explicit accounting for representation costs; method limitations are not problem-wide lower bounds.
- Tensor-character work: separate complexity axes and state which parameters are fixed in each asymptotic statement.
- Discovery workflow: external review, negative findings, unsuccessful approaches and effort accounting are evidence worth preserving, with careful source attribution.

## Audit and stop rule
Objective: capture the public assessment accurately and preserve its limitations, not reproduce or optimize cryptanalytic techniques. Baseline: CIRG statement dated 2026-11-30. No new construction, bound, proof or novelty claim. Independent manuscript/proof audit: outstanding; no Lean replay warranted by this statement alone. Budget: one bounded source review and archival record. Next useful evidence: publicly accessible author materials and independent assessments of scope, defensive implications and verification status. Do not infer security guarantees from an absence of reported attacks. Stop after source-linked record and scope review; no attack implementation, optimization or practical targeting.

## Status
External assessment ingested; upstream verification blocked by access failure. No promotion to NIGHTFALL certified results. Preserve source attribution; no wholesale upstream copying.
