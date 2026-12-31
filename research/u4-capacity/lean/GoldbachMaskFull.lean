import GoldbachMaskTransfer

/-!
# A maximal deletion table makes every unmarked residue internally populated
-/

namespace MaskFull
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open AvoidScale PeelRows FreeCoverage PeelStable

def filled (N : ℕ) (B : ℝ) (U : Finset ℕ) (J : Marks) : Prop :=
  ∀ p ∈ primes N, ∀ n : ℕ, (p,n % p) ∉ J → B / p < ((row p U (n % p)).card:ℝ)

theorem stable_of {N : ℕ} {B : ℝ} {S : Finset ℕ} {J : Marks}
    (h : filled N B (keep N S J) J) : stable N B (keep N S J) :=
  fun p hp n hn => h p hp n ((retained.mp hn).2 p hp)

theorem witness {N p n : ℕ} {B : ℝ} {U : Finset ℕ} {J : Marks}
    (hb : 0 ≤ B) (h : filled N B U J) (hp : p ∈ primes N) (hn : (p,n % p) ∉ J) :
    ∃ d ∈ U, d % p = n % p := by
  have ht := lt_of_le_of_lt (div_nonneg hb (Nat.cast_nonneg _)) (h p hp n hn)
  obtain ⟨d,hd⟩ := card_pos.mp (Nat.cast_pos (α:=ℝ) |>.mp ht)
  exact ⟨d,mem_filter.mp hd⟩

theorem maximal {N : ℕ} (hll : 1 ≤ log (log N)) (S : Finset ℕ) (B : ℝ) :
    ∃ J, J ∈ family N B S ∧ (cost N J < 4 * log (log N) → filled N B (keep N S J) J) := by
  have h₀ : ∅ ∈ family N B S := by
    obtain ⟨ha,hb⟩ := trivial_marks N S
    exact mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by rw [ha]; linarith,
      by rw [ha,hb,mul_zero,add_zero]⟩
  obtain ⟨J,hj,hmax⟩ := exists_max_image (family N B S) Finset.card ⟨∅,h₀⟩
  refine ⟨J,hj,?_⟩
  intro hcost p hp n hne
  by_contra! h
  have hpr := (Nat.mem_primesLE.mp hp).2
  have hlt := Nat.mod_lt n hpr.pos
  have hsum := PeelRows.next hp hlt hne
  have hpos : (1:ℝ) ≤ p := by exact_mod_cast hpr.pos
  have h₁ := (one_div_le_one_div_of_le zero_lt_one hpos).trans (by norm_num : (1:ℝ)/1 ≤ 1)
  have h₂ := loss (N:=N) (p:=p) (r:=n % p) S J
  obtain ⟨hi,_,hl⟩ := mem_filter.mp hj
  have hin : insert (p,n % p) J ∈ family N B S := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset
      (mem_product.mpr ⟨hp,mem_range.mpr (hlt.trans_le (Nat.mem_primesLE.mp hp).1)⟩)
      (mem_powerset.mp hi)),?_,?_⟩
    · rw [hsum]
      linarith
    rw [hsum,mul_add,← mul_div_assoc,mul_one]
    linarith only [hl,h,h₂]
  have hc := hmax _ hin
  rw [card_insert_of_notMem hne] at hc
  omega

theorem extract :
    ∀ᶠ N : ℕ in atTop, ∀ S ⊆ range N, ∀ B : ℝ, 0 ≤ B →
    5*log (log N)*B + 3*SliceTail.err N < S.card →
    ∃ J, cost N J < 4*log (log N) ∧ filled N B (keep N S J) J ∧
      (S.card:ℝ) ≤ (keep N S J).card + 5*log (log N)*B := by
  filter_upwards [AvoidScale.small,ProfileSquares.asymptotics] with N ha h
  intro S hs B hb hlarge
  obtain ⟨J,hj,hk⟩ := maximal h.2.2.1 S B
  obtain ⟨_,hh,hcost⟩ := mem_filter.mp hj
  have h₁ := mul_le_mul_of_nonneg_left hh hb
  rcases lt_or_ge (cost N J) (4 * log (log N)) with h|h
  · exact ⟨J,h,hk h,by linarith only [h₁,hcost]⟩
  have h₂ := ha (table J) (fun _ _ => filter_subset _ _) h hh
  have hi : keep N S J ⊆ AvoidRows.left N (primes N) (table J) 1 0 := by
    intro n hn
    obtain ⟨hn,hj⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hs hn,by simp [Nat.ModEq,Nat.mod_one],hj⟩
  have h₃ := (Nat.cast_le.mpr (card_le_card hi)).trans h₂
  linarith only [h₁,hcost,h₃,hlarge]

end
end MaskFull
