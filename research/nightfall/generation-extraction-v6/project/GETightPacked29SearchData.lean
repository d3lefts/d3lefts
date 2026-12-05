import GETightPacked29Data

namespace Nightfall.GEv6

def packedTight29Candidates : List (BitVec 16) :=
  (List.range 128).flatMap packedTight29Block

def packedTight29BranchCheck (x : BitVec 16) : Bool :=
  xorExcludes 5 (nextXorCandidatesWith packedTight29Candidates
    (trieOfList packedTight29Candidates) x)

end Nightfall.GEv6
