import GETightPacked19Data

namespace Nightfall.GEv6

def packedTight19Candidates : List (BitVec 16) :=
  (List.range 128).flatMap packedTight19Block

def packedTight19BranchCheck (x : BitVec 16) : Bool :=
  xorExcludes 5 (nextXorCandidatesWith packedTight19Candidates
    (trieOfList packedTight19Candidates) x)

end Nightfall.GEv6
