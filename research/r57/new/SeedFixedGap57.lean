import SeedBalance57
import SeedProgress57
/-! For every fixed even gap, an entire progression works for both
orders simultaneously, for every Valid table of the given size. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace Goldbach18.Seed57
open Seed56 Cross49

theorem fixed_gap (k A B d : ℕ) (hd : 0 < d) (even : d%2=0) :
    ∃ x u, 0 < u ∧ ∀ t : ℕ,
      let p := x+u*t
      B < p ∧ Neighbors B d p ∧
      ∀ (M : Machine k) (o z : Fin k), Valid M o z →
        Expensive M o A p (p+d) ∧ Expensive M o A (p+d) p := by
  let K := B+k^(4*A+4)
  obtain ⟨x,u,hu,h⟩ := neighbors K hd even
  refine ⟨x,u,hu,?_⟩
  intro t
  let p := x+u*t
  obtain ⟨hp,l,r,c,np,nq⟩ := h t
  have le := Nat.le_of_dvd (show 0 < p by unfold p;omega) (Nat.minFac_dvd p)
  have hi : B < p := by unfold p K at *;omega
  refine ⟨hi,⟨hp,by unfold K at l;omega,by unfold K at r;omega,c,np,nq⟩,?_⟩
  intro M o z v
  apply both_orders v (by omega) (by omega) np nq (by omega)
  unfold K at l r
  omega

end Goldbach18.Seed57
#print axioms Goldbach18.Seed57.fixed_gap

