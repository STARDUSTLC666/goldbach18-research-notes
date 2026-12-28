import RiseMerge56
/-! Local lower bounds. Even the crossings charged to an arbitrary
subset of the input boundaries must already pay for their own size. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Goldbach18.Rise56
open Seed55 Seed56 Cross49 Finset
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q r s n : ℕ}
  {x y : A k} {L : Logs k} {S : Finset ℤ}

theorem local_cost (v : Valid M o z) (hp : 2≤p) (hq : 2≤q) (hr : 1 ≤ r) (hs : 2 ≤ s)
    (big : p+q<r+s) (w : Walk M x y n L) (p0 : x.p=0)
    (inp : Seed55.view x=pair o p q) (u : Seed55.view y=pair o r s)
    (inside : S⊆Icc (1:ℤ) ((p:ℤ)+q+3)) (m : ℕ) :
    S.card*m ≤ (∑ i ∈ S, (L i).length)+4*deficit k m ∧
    (S.filter fun i => (L i).length=m).card ≤ 4*k^m := by
  let C := color4 y p r s
  have near (i : ℤ) (hi : i∈S) (j : ℤ) (hj : j∈S) (e : C i=C j)
      (e' : L i=L j) : j ≤ i := by
    by_contra! lt
    obtain ⟨li,_⟩ := mem_Icc.mp (inside hi)
    obtain ⟨_,uj⟩ := mem_Icc.mp (inside hj)
    obtain ⟨same,h|h⟩ := extract li lt e
    · exact no_left v hp hq hr hs big w p0 inp u li lt h same e'
    exact no_copy v (by omega) hq hr hs big w p0 inp u h lt uj same e'
  let h : Keys k 4 S.card (∑ i ∈ S, (L i).length) :=
    ⟨S,L,C,rfl,le_rfl,fun i hi => limit big (mem_Icc.mp (inside hi)).2,
      fun i hi j hj e eq =>
        (near j hj i hi e.symm eq.symm).antisymm (near i hi j hj e eq)⟩
  exact ⟨h.exact_cost o m,h.count o m⟩

theorem sparse (v : Valid M o z) (hp : 2≤p) (hq : 2≤q) (hr : 1 ≤ r) (hs : 2 ≤ s)
    (big : p+q<r+s) (w : Walk M x y n L) (p0 : x.p=0)
    (inp : Seed55.view x=pair o p q) (u : Seed55.view y=pair o r s)
    (inside : S⊆Icc (1:ℤ) ((p:ℤ)+q+3)) (m : ℕ) :
    (S.filter fun i => (L i).length < m).card ≤ 4*∑ j ∈ range m, k^j := by
  have id (t : ℕ) : (S.filter fun i => (L i).length=t).card ≤ 4*k^t :=
    (local_cost v hp hq hr hs big w p0 inp u inside t).2
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum (s:=range m) (fun j _ => id j))
  simp only [card_filter]
  rw [sum_comm (s:=range m)]
  apply sum_le_sum
  intro i _
  simp [sum_ite_eq]

end Goldbach18.Rise56
#print axioms Goldbach18.Rise56.local_cost
#print axioms Goldbach18.Rise56.sparse
