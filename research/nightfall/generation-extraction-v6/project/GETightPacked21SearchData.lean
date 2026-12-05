import GETightPacked21Data

namespace Nightfall.GEv6

def packedTight21Candidates : List (BitVec 16) :=
  (List.range 128).flatMap packedTight21Block

def packedTight21BranchCheck (x : BitVec 16) : Bool :=
  xorExcludes 5 (nextXorCandidatesWith packedTight21Candidates
    (trieOfList packedTight21Candidates) x)

end Nightfall.GEv6
