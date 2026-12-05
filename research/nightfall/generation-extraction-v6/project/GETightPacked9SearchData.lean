import GETightPacked9Data

namespace Nightfall.GEv6

def packedTight9Candidates : List (BitVec 16) :=
  (List.range 128).flatMap packedTight9Block

def packedTight9BranchCheck (x : BitVec 16) : Bool :=
  xorExcludes 5 (nextXorCandidatesWith packedTight9Candidates
    (trieOfList packedTight9Candidates) x)

end Nightfall.GEv6
