# Where the tensors came from

These scripts are optional. The mathematical check is much smaller and uses verify_lifts.py in the parent folder.

Run bash discovery/search.sh small from the parent folder to regenerate the alternating form and quintics. The complete command is bash discovery/search.sh. It needs a C++17 compiler with the GNU standard headers and Python 3.10 or newer. The full candidate search can take tens of minutes or more and uses substantially more memory than the exact checks. Everything runs in a fresh temporary directory. The preparation order and coefficient encodings are frozen here for comparison with SEARCH.sha256.

## Ten-node alternating form

Write a_i for the power basis and M for multiplication by the node coordinate. Factor the symmetric form into an alternating form and an alternating determinant. To search efficiently, with the two equal axis slots fixed divide the last two coordinate variables' Vandermonde factor out of the four-variable determinant. The remaining skew expansion uses the ten terms in four.py and wedge.py. Condition rows can be processed by increasing sum of indices. Replacing an out-of-range power multiplies an entry already solved at lower weight by one or more coefficients of g. Integer identities of the full 24-term sum in the verifier make correctness independent of this search reduction.

## Seven-node symmetric forms

Use the monic polynomial g and the scaled faults D(t) from page 9. Write delta(b,l) for the coordinate array of the symmetric power D(t)^b summed over nodes with weights t^l/g'(t). For b=1 it is the power basis vector with index l. For b=2 the entries follow from the off-diagonal moment identity on page 15. For b=3, apply the b=2 formula to a remaining factor after applying it to the first two. This is interpolation in the first moments. The n scaled moments are independent when specialized at distinct nodes.

The code drops clean indices occurring at least d−2 times in a tensor entry. It sets the contractions with each triple moment to zero. It also kills each pair moment against the specified axis and one ordinary vector, and each product of two pair moments against the remaining repeated axis. The ansatz is stronger than vanishing on edited planes because an identical fault in three slots has to contract to zero against arbitrary remaining slots. Failure of that ansatz would not give a lower bound.

Weight j is assigned to c_j and the term at I has weight sum(I) minus the target weight. The unknowns are coefficients of all allowed partitions of that weight. Ordering the terms by decreasing ordinary degree makes search easier. The sextic searches further cap ordinary degree at 16 and 13 respectively. Neither cap is an assumption in the verification. Discovery solves the resulting integer systems modulo 1,000,003. Rescaling the selected solutions and verifying the contractions over the integers removes the finite-field assumption. The check in the parent directory uses polynomial remainders, with no import of the discovery code.

## Dimensions

| Target | Number of unknowns | Scale for the selected solution |
| --- | ---: | ---: |
| 00112 | 44,416 | 12 |
| 00122 | 35,858 | 24 |
| 01122 | 28,749 | 12 |
| 111222 | 69,076 | 108 |
| 000222 | 117,674 | 216 |

In the last matrix the second right-hand side addresses a redundant monomial. Only the first right-hand side is used. All five clean restrictions and all tail conditions are checked directly. The C++ output ordering is fixed. The earlier sparse implementation quick.cpp is retained for comparison. A repeat using fast.cpp produced identical quintic certificates.
