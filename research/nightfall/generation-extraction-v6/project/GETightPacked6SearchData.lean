import GETightPacked6Data

namespace Nightfall.GEv6

def packedTight6Candidates : List (BitVec 16) :=
  (List.range 128).flatMap packedTight6Block

def packedTight6BranchCheck (x : BitVec 16) : Bool :=
  xorExcludes 5 (nextXorCandidatesWith packedTight6Candidates
    (trieOfList packedTight6Candidates) x)

end Nightfall.GEv6
