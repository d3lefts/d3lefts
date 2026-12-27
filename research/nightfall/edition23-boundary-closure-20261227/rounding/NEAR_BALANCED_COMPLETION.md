# Completion of small-deficit, capacity-two witness arrangements

Independent consequence of the balanced-array bicriticality theorem, 2026-12-27. This is a structural necessary condition for possible improvements on the low boundary, not a proof of the four global exact optima.

Use the five-grid tier-two model. Let W be any price-certificate candidate meeting every tier-two box, with no tier-two box meeting more than two W points. Suppose |W|=4374−t for t∈{1,2,3}. Then W is contained in a globally balanced arrangement W0 of 4374 distinct points having exactly two witnesses in every tier-two box.

## Proof

Every tier-two shape partitions the ambient 10 scalar coordinates into boxes indexed by its seven fixed positions. Since a shape has 3^7 boxes, exactly t of its boxes have one witness and all others have two. Regard the t singleton boxes as the missing-index tuples on that shape.

Their marginal multisets on any subset of its fixed scalar coordinates are independent of which shape is used: each is obtained by subtracting the observed W marginal from the uniform target marginal (two points per box). Every subset of at most five of the ten scalar coordinates lies in some tier-two shape, because at most two physical grids are doubled in such a subset. Thus all deficiency marginals of size at most five agree on shared coordinates.

Choose one seed shape and a subset R of at most t−1 fixed coordinate positions separating its t distinct missing tuples. This exists by successively choosing a coordinate that splits a remaining collision class; at most t−1 splits are needed. For each scalar coordinate c, the deficiency marginal on R∪{c} is defined and uniquely assigns a missing value to every label from the distinct R-patterns. These assignments reconstruct t full tuples.

For any other shape, choose a separator R' of size at most t−1 within that shape's missing tuples. The common deficiency marginal on R∪R' aligns its t distinct R' patterns bijectively with the t seed R patterns. For any coordinate c of that shape, R∪R'∪{c} has at most five coordinates; its common deficiency marginal confirms that the assigned c value in the reconstructed tuple agrees with that shape's missing tuple. Thus the reconstructed tuples simultaneously fill every shape's deficits. They are distinct, because in the seed shape they project to distinct deficit boxes.

None of the reconstructed tuples can duplicate a point already in W. Suppose one such b=(x,y) does, and the fixed-x slice has m missing tuples. After adding deficits, every two-coordinate projection of that slice has multiplicity two, so every column symbol occurs six times (counting multiplicities). Each of b's pair cells in that slice was singleton before completion; thus any other previously present point agrees with y in at most one coordinate, and every other missing tuple in the slice agrees in at most one coordinate (two different missing tuples cannot project into the same deficit box). Total coordinate agreements against y among all rows other than its original copy are 5·(6−1)=25. Among the m added rows there are at most 5+(m−1) agreements (missing duplicate b and at most one for each other). Therefore the 17−m other original rows must have at least 21−m agreements, though each can have at most one. Contradiction.

This constructs distinct W0 with exact two hits per tier-two box.

## Consequences

The [balanced-lift bicriticality](GENERAL_BICRITICALITY.md) and single-deletion perfect 2-matching show that, within the specified capacity-two hypothesis:

- No such W missing two or three points can certify any of the four demands q=L+1..L+4.
- Missing one point cannot certify q=L+2..L+4.
- Rounding permits one missing point at q=L+1 for the explicit balanced certificate, giving the strict upper 4373.

Hence any improved certificate for the last three low demands with one, two or three fewer than 4374 witnesses must have some tier-two box containing at least three witnesses. The statement is limited to t≤3, not a general higher-deficit completion theorem.

This is a proof by finite marginal consistency and incidence counting, with no numerical solver premise or claim of global priority or independent Lean certification.
