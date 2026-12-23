# Fermat polygonal multiplicity — external intake, 2026-12-22

Source: Will Howe, Grant Huffman, Jensen Kohlmeyer, Liam Kruer, Fermat's Exact Polygonal Multiplicity Problem, Hexagon v1, deposited 2026-12-19. https://hexagonmath.org/2612.04215v1 ; full four-page PDF https://hexagonmath.org/pdf/2612.04215v1 . Manuscript dated Dec 15. Record declares primarily AI-generated text and no human understanding/checking. Credit external contributors; not a NIGHTFALL result.

## Representation and results
For r>=2, s>=3, P_s(r)=r+(s-2)r(r-1)/2. The fiber cardinality A(N) counts distinct s (each sequence strictly increases). Lemma 2.1 converts membership to r(r+1)<=2N, r|2N, r-1|2(N-1). Theorems 1.1 and 2.3 give A(2^m)=tau(m)-1 (m>=2), A(2^m+1)=tau(odd part of m) (m>=1). Thus all positive cardinalities occur. Mechanism: Mersenne divisibility converts candidate indices to divisors of exponent. Theorem 3.1 uses CRT, exclusion of small odd primes, and summable tail <=2X/Y to establish positive natural density for every multiplicity, lower bound 1/(8D^2), D=2^k lcm_{1<=d<=k}(2^d-1). Theorem 4.2 uses Linnik's theorem to construct witnesses with log L(k)=O(k^2).

## Exact finite witness and limitation
Theorem 5.1 reports L(28)=14189300403201. Prior upper witness credited to Husnain Raza, prior lower bound to Donovan Johnson (OEIS A063778). Independently evaluated the following exact BigInt JS loop in this intake:
```js
const H=14189300403201n; let a=[];
for(let r=2n;r*(r+1n)<=2n*H;r++)
 if(2n*H%r===0n && 2n*(H-1n)%(r-1n)===0n) a.push(String(r));
```
Output: 2,3,6,9,11,14,18,21,27,33,53,66,69,86,129,161,171,198,209,378,513,726,801,1089,1161,10241,45657,140481. Exactly 28, agrees with paper. This verifies upper witness only, not minimality. Authors' lower-bound computation uses CRT compatibility graph on indices 2..80 (94 cliques of size 19, none of size 20, reported), then group counts over blocks of 16 with high-index progressions; only two candidates reportedly survive. Full enumeration not replayed; source archive not inspected; no independent human review or priority clearance.

## Discovery graph / transfer
Problem: prescribed fiber cardinality -> representation: divisor/congruence predicates -> mechanism: CRT compatibility and summable progression tails -> operator: finite clique bound plus tail exclusion -> construction: exact multiplicity witnesses -> certificate: integer divisibility and exhaustive coverage -> limitation: minimality requires global replay -> transfer: EFSC-style finite obstruction catalogs and recoverability fiber multiplicities. This is a proposed transfer, not subsumption of EFSC or a new theorem.

Next cheapest decisive experiment: independently enumerate compatibility cliques of size 19 and 20 using bitsets, then develop a segmented exact replay for the minimality computation with immutable interval receipts. Stop before full sweep if clique counts disagree. Separate existence, exact multiplicity, minimality and historical priority gates.
