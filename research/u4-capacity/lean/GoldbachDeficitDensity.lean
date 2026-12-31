import GoldbachDeficitMass

/-!
# Exact density factors and the Euler cost of the base progression
-/

namespace DeficitDensity
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open AvoidRows PrimeFamilies EulerBounds ProductProfile DeficitMass ExplicitCertificates

def remaining (J : Finset ℕ) (R : Table) := ∏ p ∈ J, (1 - share R p)

theorem exact_density {P B : Finset ℕ} {R : Table} (hp : good P) (hi : B ⊆ P)
    (h : DeficitMass.valid B R) :
    density P (blocked B R) * E P = remaining B R := by
  have he : P.filter (fun p => p ∈ B) = B := by
    ext p
    exact mem_filter.trans ⟨And.right,fun hb => ⟨hi hb,hb⟩⟩
  rw [density,E,← prod_mul_distrib]
  have H (p : ℕ) (hh : p ∈ P) :
      (1 - freq (blocked B R) p) * factor p = if p ∈ B then 1 - share R p else 1 := by
    have h₁ : 1 < (p:ℝ) := by exact_mod_cast (hp p hh).one_lt
    have h₂ : 0 < (p:ℝ)-1 := by linarith
    have h₃ : 0 < (p:ℝ) := by linarith
    by_cases hb : p ∈ B
    · rw [freq,blocked,ite_eq_left hb,card_insert_of_notMem (h p hb).2,ite_eq_left hb,share,factor]
      push_cast
      field_simp
      ring
    rw [freq,blocked,ite_eq_right hb,ite_eq_right hb,factor]
    simp only [insert_empty_eq,card_singleton,Nat.cast_one]
    field_simp
  rw [prod_congr rfl H,← prod_filter,he]
  rfl

def usable (N m : ℕ) := ClassLift.others (cutoff N) m

theorem base {N m : ℕ} (hm : 1 ≤ m) (hll : 1 ≤ log (log N))
    (hL : 2048 * log (log N) ≤ log N) :
    log N / 1024 ≤ E (usable N m) * ClassParameters.P m := by
  obtain ⟨ht,_,he,_⟩ := ProductLevels.size hll hL
  have hs : (cutoff N).primesLE ⊆ usable N m ∪ m.primeFactors := by
    intro p hp
    by_cases hd : p ∣ m
    · exact mem_union_right _ (Nat.mem_primeFactors.mpr
        ⟨(Nat.mem_primesLE.mp hp).2,hd,Nat.ne_of_gt hm⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hp,hd⟩)
  have hg : good (usable N m) := ClassLift.good_others _ _
  exact (he.trans (EulerBounds.lower ht.le)).trans
    ((ClassParameters.mono (hg.union (good.factors m)) hs).trans
      (ClassParameters.union hg (good.factors m)))

theorem level_cost {N m : ℕ} {B : Finset ℕ} {R : Table} (hll : 1 ≤ log (log N))
    (hL : 2048 * log (log N) ≤ log N) (hi : B ⊆ usable N m) (h : DeficitMass.valid B R)
    (hw : charge B R ≤ 5 * log (cutoff N)) :
    2 * ProductWeights.load (usable N m) (blocked B R) ≤ log (MarkedUniform.levelZ N) := by
  obtain ⟨ht,h₁,_⟩ := ProductLevels.size hll hL
  have hp : good (usable N m) := ClassLift.good_others _ _
  have hx : usable N m ⊆ Icc 1 (cutoff N) := fun p h' =>
    mem_Icc.mpr ⟨(hp p h').pos,(Nat.mem_primesLE.mp (mem_filter.mp h').1).1⟩
  have hs : (usable N m).card ≤ cutoff N := by simpa using card_le_card hx
  rw [MarkedUniform.levelZ,Nat.cast_pow,log_pow]
  push_cast
  linarith only [expense hp hi h,PeelPrice.weighted hp ht.le hs,h₁,hw]

end
end DeficitDensity
