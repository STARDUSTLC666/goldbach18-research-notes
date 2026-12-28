import RiseBoth56
import RiseRank56
import SeedRate56
/-! All p+q+3 boundaries, at most four copies of each word. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Goldbach18.Rise56
open Seed56 Seed55 Cross49 Finset
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q r s n : ℕ}

theorem keys (v : Valid M o z) (hp : 2≤p) (hq : 2≤q) (hr : 1 ≤ r) (hs : 2 ≤ s)
    (big : p+q<r+s) (g : run M (pair o p q) n=some (pair o r s)) :
    Nonempty (Keys k 4 (p+q+3) n) := by
  let x : A k := ⟨o,0,(pair o p q).2⟩
  have inp : Seed55.view x=pair o p q := by simp [x,Seed55.view,pair]
  rw [←inp] at g
  obtain ⟨y,L,w,u⟩ := realize g
  let S := Icc (1:ℤ) ((p:ℤ)+q+3)
  let C := color4 y p r s
  have near (i : ℤ) (hi : i∈S) (j : ℤ) (hj : j∈S) (e : C i=C j)
      (e' : L i=L j) : j ≤ i := by
    by_contra! lt
    obtain ⟨li,_⟩ := mem_Icc.mp hi
    obtain ⟨_,uj⟩ := mem_Icc.mp hj
    obtain ⟨same,h|h⟩ := extract li lt e
    · exact no_left v hp hq hr hs big w rfl inp u li lt h same e'
    exact no_copy v (by omega) hq hr hs big w rfl inp u h lt uj same e'
  refine ⟨⟨S,L,C,?_,w.cost S,?_,?_⟩⟩
  · simp only [S,Int.card_Icc]
    omega
  · exact fun i hi => limit big (mem_Icc.mp hi).2
  intro i hi j hj e eq
  exact (near j hj i hi e.symm eq.symm).antisymm (near i hi j hj e eq)

theorem all_steps (v : Valid M o z) (hp : 2≤p) (hq : 2≤q) (hr : 1 ≤ r) (hs : 2 ≤ s)
    (big : p+q<r+s) (g : run M (pair o p q) n=some (pair o r s)) (m : ℕ) :
    (p+q+3)*m ≤ n+4*deficit k m := by
  obtain ⟨h⟩ := keys v hp hq hr hs big g
  exact h.exact_cost o m

end Goldbach18.Rise56
#print axioms Goldbach18.Rise56.keys
#print axioms Goldbach18.Rise56.all_steps
