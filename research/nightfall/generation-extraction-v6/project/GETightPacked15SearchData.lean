import GETightPacked15Data

namespace Nightfall.GEv6

def packedTight15Candidates : List (BitVec 16) :=
  (List.range 128).flatMap packedTight15Block

def packedTight15BranchCheck (x : BitVec 16) : Bool :=
  xorExcludes 5 (nextXorCandidatesWith packedTight15Candidates
    (trieOfList packedTight15Candidates) x)

end Nightfall.GEv6
