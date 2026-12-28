import DropPowers60
/-! Rotate a counted set of residues within a full period.
No primality testing or simulation is needed above the period. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
namespace Goldbach18.Drop60
open Seed55 Cross49 Strip58 Port56 Drift59 Finset Powers58
variable {k c d x L N : ℕ} {M : Machine k} {o z : Fin k}

def residues (d L : ℕ) := (range L).filter (fun j => j.Coprime d)
def rotate (L x j : ℕ) := if x%L ≤ j then j-x%L else j+L-x%L

lemma cycle (x : ℕ) {j : ℕ} (h : j < L) :
    rotate L x j < L ∧ (x+rotate L x j)%L=j := by
  have a := Nat.mod_lt x (show 0 < L by omega)
  rw [← Nat.mod_add_mod]
  unfold rotate
  split
  · exact ⟨by omega,by rw [show x%L+(j-x%L)=j by omega,Nat.mod_eq_of_lt h]⟩
  exact ⟨by omega,by rw [show x%L+(j+L-x%L)=j+L by omega,Nat.add_mod_right,
    Nat.mod_eq_of_lt h]⟩

theorem rotated (v : Valid M o z) (g : Guard M o c d) (hx : 2 ≤ x)
    (dv : d ∣ L) (le : L ≤ N) :
    ∃ T : Finset ℕ, T ⊆ range N ∧ T.card = (residues d L).card ∧
      ∀ i ∈ T, Power M o c (x+i) := by
  have good (j) (h : j ∈ residues d L) := cycle x (mem_range.mp (mem_filter.mp h).1)
  refine ⟨(residues d L).image (rotate L x),?_,card_image_of_injOn ?_,?_⟩
  · intro i hi
    obtain ⟨j,h,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr ((good j h).1.trans_le le)
  · intro j hj t ht e
    exact (good _ hj).2.symm.trans ((congrArg (fun a => (x+a)%L) e).trans (good _ ht).2)
  intro i hi
  obtain ⟨j,h,rfl⟩ := mem_image.mp hi
  apply g.power v (by omega)
  have shift := (Nat.mod_modEq (x+rotate L x j) L).of_dvd dv
  rw [(good _ h).2] at shift
  rw [Nat.coprime_iff_gcd_eq_one,← shift.gcd_eq]
  exact (mem_filter.mp h).2

theorem largePack {N : Machine 18} {i z : Fin 18} (v : Valid N i z) (hx : 2 ≤ x) :
    ∃ T : Finset ℕ, T ⊆ range 210 ∧ 48 ≤ T.card ∧
        ∀ j ∈ T, Power N i 17 (x+j) := by
  have h : ∀ d ∈ six, d*(210/d) ≤ 210 ∧ 48 ≤ (residues d (d*(210/d))).card := by
    decide +kernel
  obtain ⟨d,hd,g⟩ := guard18 v
  obtain ⟨T,t,e,f⟩ := rotated v g hx (dvd_mul_right d _) (h d hd).1
  exact ⟨T,t,e.symm ▸ (h d hd).2,f⟩

theorem portPack {f : Plug} {z : Fin 18} (v : Valid (board f) 14 z) (hx : 2 ≤ x) :
    ∃ T : Finset ℕ, T ⊆ range 210 ∧ 70 ≤ T.card ∧
        ∀ j ∈ T, Power (board f) 14 10 (x+j) := by
  have h : ∀ d ∈ small, d ∣ 210 ∧ 70 ≤ (residues d 210).card := by decide +kernel
  obtain ⟨d,hd,g⟩ := guardPort v
  obtain ⟨T,t,e,w⟩ := rotated v g hx (h d hd).1 le_rfl
  exact ⟨T,t,e.symm ▸ (h d hd).2,w⟩

end Goldbach18.Drop60
#print axioms Goldbach18.Drop60.rotated
#print axioms Goldbach18.Drop60.largePack
#print axioms Goldbach18.Drop60.portPack
