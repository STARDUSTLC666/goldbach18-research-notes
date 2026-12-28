import LocalBound56
/-! A concrete threshold and a prime on either side of the tape. -/
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 6200000
namespace Goldbach18.Rise56
open Seed56 Cross49
variable {M : Machine 18} {o z : Fin 18} {p q r s n : ℕ}

theorem numeric (v : Valid M o z) (hp : 2≤p) (hq : 2≤q) (hr : 1 ≤ r) (hs : 2 ≤ s)
    (big : p+q<r+s) (g : run M (pair o p q) n=some (pair o r s)) :
    5*(p+q+3) ≤ n+470756 := by
  have h := all_steps v hp hq hr hs big g 5
  have e : 4*deficit 18 5=470756 := by
    decide +kernel
  omega

theorem cutoff (v : Valid M o z) (hp : 2≤p) (hq : 2≤q) (hr : 1 ≤ r) (hs : 2 ≤ s)
    (big : p+q<r+s) (g : run M (pair o p q) n=some (pair o r s))
    (high : 470762≤p+q) : 4*(p+q)+20<n := by
  have := numeric v hp hq hr hs big g
  omega

theorem example18 (v : Valid M o z) :
    ∃ t u, run M (pair o 524287 2) t=some (pair o 524289 2) ∧
      run M (pair o 2 524287) u=some (pair o 524289 2) ∧
      2150704≤t ∧ 2150704≤u := by
  have pr : Nat.Prime 524287 := by norm_num
  obtain ⟨t,f,_⟩ := (merge v pr Nat.prime_two).exists
  obtain ⟨u,g,_⟩ := (merge v Nat.prime_two pr).exists
  have a := numeric v pr.two_le le_rfl (by decide) le_rfl (by decide) f
  have b := numeric v le_rfl pr.two_le (by decide) le_rfl (by decide) g
  exact ⟨t,u,f,g,by omega,by omega⟩

end Goldbach18.Rise56
#print axioms Goldbach18.Rise56.cutoff
#print axioms Goldbach18.Rise56.example18
