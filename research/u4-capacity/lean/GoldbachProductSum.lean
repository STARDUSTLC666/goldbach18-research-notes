import GoldbachProductWeights
import GoldbachProductTransfer

/-!
# A finite sum that is constant on the sifted set
-/

namespace ProductSum
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open AvoidRows PrimeFamilies ProductMean ProductWeights ProductAtoms ProductSeries

def term (P : Finset ℕ) (R : Table) (J : Finset ℕ) := tensor P (atom R J)

def linear (P : Finset ℕ) (R : Table) (z n : ℕ) := ∑ J ∈ cuts P z, term P R J n

theorem all_periodic (P : Finset ℕ) (R : Table) (z : ℕ) :
    PeriodicAt (value P) (linear P R z) :=
  fun _ _ e => sum_congr rfl fun J _ => period (fun p _ => periodic R J p) _ _ e

theorem on_survivors {P : Finset ℕ} {R : Table} {n : ℕ} (h : avoids P R n) (z : ℕ) :
    linear P R z n = share P R z := by
  refine sum_congr rfl fun J _ => prod_congr rfl fun p hp => ?_
  simp only [atom,bias,h p hp,ite_false,sub_zero]

theorem short {P : Finset ℕ} {R : Table} (hv : valid P R) (z : ℕ) :
    series (value P) z z (linear P R z) := by
  have hi (J : Finset ℕ) (hj : J ∈ cuts P z) : J ⊆ P :=
    mem_powerset.mp (mem_filter.mp hj).1
  have hg (J : Finset ℕ) (hj : J ∈ cuts P z) := hv.1.sub (hi J hj)
  have hc : (cuts P z).card ≤ z := by
    have h : (cuts P z).card ≤ (Icc 1 z).card := by
      apply card_le_card_of_injOn value
      · exact fun J hj => mem_Icc.mpr ⟨(hg J hj).pos,(mem_filter.mp hj).2⟩
      exact fun J hj K hk e => (hg J hj).pf.symm.trans ((congrArg Nat.primeFactors e).trans
        (hg K hk).pf)
    simpa using h
  refine ⟨Finset ℕ,cuts P z,term P R,hc,fun _ => rfl,?_⟩
  intro J hj
  refine ⟨fun n => ?_,value J,(hg J hj).pos,(mem_filter.mp hj).2,value_dvd (hi J hj),?_⟩
  · rw [term,tensor,Finset.abs_prod]
    have ht := prod_le_prod₀ (s:=P) (fun p _ => abs_nonneg (atom R J p n))
      (fun p hp => small (hv.1 p hp).pos (hv.2 p hp) J n)
    simpa using ht
  intro a b e
  apply prod_congr rfl
  intro p _
  by_cases hp : p ∈ J
  · exact periodic R J p _ _ (e.of_dvd (dvd_prod_of_mem id hp))
  simp only [atom,hp,ite_false]

theorem cross_term {P : Finset ℕ} {R : Table} (hv : valid P R) {J K : Finset ℕ}
    (hj : J ⊆ P) (hk : K ⊆ P) :
    mean (value P) (fun n => term P R J n * term P R K n) =
      if J = K then density P R * law P R J else 0 := by
  let f := fun p n => atom R J p n * atom R K p n
  have he : (fun n => term P R J n * term P R K n) = tensor P f :=
    funext fun _ => prod_mul_distrib.symm
  have hp : ∀ p ∈ P, PeriodicAt p (f p) := fun p _ _ _ e =>
    congrArg₂ (· * ·) (periodic R J p _ _ e) (periodic R K p _ _ e)
  rw [he,formula hv.1 f hp]
  split
  next h =>
    subst K
    rw [density,law,mix,← prod_mul_distrib]
    exact prod_congr rfl fun p hp => by
      unfold f
      rw [cross (hv.1 p hp).pos (hv.2 p hp),ite_eq_left (Iff.rfl)]
  next h =>
    have hh : ∃ p ∈ P, ¬(p ∈ J ↔ p ∈ K) := by
      by_contra! he
      apply h
      ext p
      exact ⟨fun e => (he p (hj e)).mp e,fun e => (he p (hk e)).mpr e⟩
    obtain ⟨p,hp,hd⟩ := hh
    apply prod_eq_zero hp
    unfold f
    rw [cross (hv.1 p hp).pos (hv.2 p hp),ite_eq_right hd]

theorem second {P : Finset ℕ} {R : Table} (hv : valid P R) (z : ℕ) :
    mean (value P) (fun n => (linear P R z n)^2) = density P R * share P R z := by
  have he : (fun n => (linear P R z n)^2) =
      fun n => ∑ J ∈ cuts P z, ∑ K ∈ cuts P z, term P R J n * term P R K n := by
    funext n
    rw [sq,linear,sum_mul]
    simp_rw [mul_sum]
  rw [he,average_sum,share,mul_sum]
  refine sum_congr rfl fun J hj => ?_
  rw [average_sum]
  rw [sum_congr (s₁:=cuts P z) rfl (g:=fun K => if J = K then density P R * law P R J else 0)
    (fun K hk => cross_term hv (mem_powerset.mp (mem_filter.mp hj).1)
      (mem_powerset.mp (mem_filter.mp hk).1))]
  simp [hj]

end
end ProductSum
