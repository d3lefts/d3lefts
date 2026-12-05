import GETensorAxisCode

/-! Canonical finite enumerations for axis sites and basis sites. -/
namespace Nightfall.GEv6.TensorAxis

instance sitesFintype : (L : ℕ) → Fintype (Sites L)
  | 0 => inferInstanceAs (Fintype PUnit)
  | L+1 => by
    letI := sitesFintype L
    exact inferInstanceAs (Fintype (Fin 3 × Sites L))

instance basisSitesFintype : (L : ℕ) → Fintype (BasisSites L)
  | 0 => inferInstanceAs (Fintype PUnit)
  | L+1 => by
    letI := basisSitesFintype L
    exact inferInstanceAs (Fintype (Fin 2 × BasisSites L))

end Nightfall.GEv6.TensorAxis
