import RiseForce56
import FlowParity56
/-! No parity or primality hypothesis is needed on a rising run. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Goldbach18.Rise56
open Seed56 Seed55 Cross49
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q r s n : ℕ}
  {c : Zone} {i j : ℤ} {x y : A k} {L : Logs k}

theorem no_left (v : Valid M o z) (hp : 2≤p) (hq : 2≤q) (hr : 1 ≤ r) (hs : 2 ≤ s)
    (big : p+q<r+s) (w : Walk M x y n L) (p0 : x.p=0)
    (a : Seed55.view x=pair o p q) (b : Seed55.view y=pair o r s)
    (lo : 0 < i) (lt : i < j) (hi : j≤(p:ℤ)+1)
    (e : region y r s i=region y r s j) : L i≠L j := by
  intro eq
  have t := cheap w p0 a b lo lt hi (same_region e) eq
  have even := (must_even v hp hq hr hs big w p0 a b lo lt hi e eq).1
  have u : run M (pair o p q) n=some (pair o r s) := by rw [←a,←b];exact w.run_eq
  have even' := even_hit v (by omega) hq hr hs even u
  have hd : 0<(j-i).toNat := by omega
  by_cases inside : region y r s i=.front ∨ region y r s i=.back
  · have sum : r+s=p+q+2*((r+s-(p+q))/2-1+1) := by omega
    exact price v hp hq hr hs sum hd inside t
  push Not at inside
  apply back_to_source v (by omega) hq hr hs even even' hd
  intro l
  obtain ⟨t,g,_⟩ := t l
  exact ⟨t,by simpa only [front,back,ite_eq_right inside.1,ite_eq_right inside.2,
    Nat.add_zero] using g⟩

end Goldbach18.Rise56
#print axioms Goldbach18.Rise56.no_left
