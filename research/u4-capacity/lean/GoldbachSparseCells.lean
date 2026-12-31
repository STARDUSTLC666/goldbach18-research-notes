import GoldbachSparseBalanced

/-!
# Many distinct balanced partners for the same deletions in each dense cell
-/

namespace SparseCells
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open SparseRounds SparseFamily SparseBalanced BranchPrune BranchTable
  CommonErrors LocalTransfer PairedAsymptotic FreeCoverage
open MarkedUniform (levelZ)

def copies (N : ℕ) := Icc 1 (level N ^ 3)

def misses (C : ℝ) (N : ℕ) (A : Finset ℕ) (f : Round → ℕ → ℕ) (m i : ℕ) (S : Finset ℕ) :=
  S.filter fun n => f (m,i) n ∉ balanced (extra C) N A

def partners (C : ℝ) (N : ℕ) (A : Finset ℕ) (f : Round → ℕ → ℕ) (m n : ℕ) :=
  (copies N).filter fun i => f (m,i) n ∈ balanced (extra C) N A

def strong (C : ℝ) (N : ℕ) (A : Finset ℕ) (f : Round → ℕ → ℕ) (m n : ℕ) : Prop :=
  level N ^ 3 ≤ 2*(partners C N A f m n).card

def regular (C : ℝ) (N : ℕ) (V A : Finset ℕ) (f : Round → ℕ → ℕ) : Prop :=
  rough (levelZ N) V ∧ packed (rounds N) V A f ∧
    ∀ p ∈ primes N, ∀ q ∈ primes N, ∀ i ∈ copies N, ∀ S ⊆ V,
      (∀ x ∈ S, ∀ y ∈ S, x ≡ y [MOD p*q]) →
      4*((misses C N A f (p*q) i S).card:ℝ) ≤ quota N p q

theorem rounds_mem {N p q i : ℕ} (hp : p ∈ primes N) (hq : q ∈ primes N)
    (hi : i ∈ copies N) (hx : ExplicitCertificates.cutoff N ≤ level N) :
    (p*q,i) ∈ rounds N := by
  refine mem_union_left _ (mem_product.mpr ⟨mem_Icc.mpr
    ⟨Nat.mul_pos (prime hp).pos (prime hq).pos,?_⟩,hi⟩)
  rw [sq]
  exact Nat.mul_le_mul ((Nat.mem_primesLE.mp hp).1.trans hx)
    ((Nat.mem_primesLE.mp hq).1.trans hx)

theorem make {C : ℝ} {N : ℕ} {D V A : Finset ℕ} {f : Round → ℕ → ℕ}
    (hs : Shape N D A) (hv : V ⊆ D) (hr : rough (levelZ N) V)
    (hb : ∀ n ∈ V, n ∉ blockedSet C N A)
    (hm : packed (rounds N) V A f)
    (hl : 2 ≤ log N) (hll : 1 ≤ log (log N))
    (hx : ExplicitCertificates.cutoff N ≤ level N) : regular C N V A f := by
  refine ⟨hr,hm,?_⟩
  intro p hp q hq i hi S hS hcon
  rcases eq_empty_or_nonempty S with h|⟨d,hd⟩
  · have := MaskCapacity.base_nonneg (show 1 ≤ log N by linarith)
    have := zero_lt_one.trans_le hll
    have hp' : 1 < (p:ℝ) := by exact_mod_cast (prime hp).one_lt
    have hq' : 1 < (q:ℝ) := by exact_mod_cast (prime hq).one_lt
    simp only [h,misses,filter_empty,card_empty,Nat.cast_zero,mul_zero,quota]
    positivity
  obtain ⟨hinj,hf⟩ := hm.1 (p*q,i) (rounds_mem hp hq hi hx)
  have hsub : (misses C N A f (p*q) i S).card ≤ (slice (p*q) d (abandoned C N A)).card := by
    apply card_le_card_of_injOn (f (p*q,i))
    · intro x h
      obtain ⟨h,h'⟩ := mem_filter.mp h
      obtain ⟨ha,hx⟩ := hf x (hS h)
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨ha,h'⟩,hx.symm.trans (hcon x h d hd)⟩
    exact hinj.mono fun x h => hS (mem_filter.mp h).1
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hsub) (by norm_num : (0:ℝ) ≤ 4)).trans
    (protected_row hs (hv (hS hd)) (hb d (hS hd)) hl hll hp hq hx)

theorem plenty {C : ℝ} {N p q : ℕ} {V A S : Finset ℕ} {f : Round → ℕ → ℕ}
    (hx : 1 ≤ level N) (hr : regular C N V A f) (hp : p ∈ primes N) (hq : q ∈ primes N)
    (hS : S ⊆ V) (hcon : ∀ x ∈ S, ∀ y ∈ S, x ≡ y [MOD p*q])
    (hbig : quota N p q < S.card) :
    (S.card:ℝ) < 2*((S.filter (strong C N A f (p*q))).card:ℝ) := by
  let U := S.filter (strong C N A f (p*q))
  let W := S \ U
  let K := copies N
  let B (n : ℕ) := K.filter fun i => f (p*q,i) n ∉ balanced (extra C) N A
  have hk : K.card = level N ^ 3 := by simp [K,copies]
  have hpos : (0:ℝ) < K.card := Nat.cast_pos.mpr (hk.symm ▸ (one_le_pow₀ hx))
  have hsum : (∑ n ∈ S, ((B n).card:ℝ)) = ∑ i ∈ K, ((misses C N A f (p*q) i S).card:ℝ) := by
    unfold B misses
    simp only [← sum_boole]
    rw [sum_comm]
  have h₁ := sum_le_sum (s:=K) (fun i hi => hr.2.2 p hp q hq i hi S hS hcon)
  rw [← mul_sum,← hsum,sum_const,nsmul_eq_mul] at h₁
  have h₂ (n : ℕ) (hn : n ∈ W) : (K.card:ℝ) ≤ 2*((B n).card:ℝ) := by
    obtain ⟨hn,hn'⟩ := mem_sdiff.mp hn
    have h : ¬strong C N A f (p*q) n := fun h => hn' (mem_filter.mpr ⟨hn,h⟩)
    have he : (partners C N A f (p*q) n).card + (B n).card = K.card :=
      card_filter_add_card_filter_not (s:=K) (fun i => f (p*q,i) n ∈ balanced (extra C) N A)
    unfold strong at h
    exact_mod_cast (show K.card ≤ 2*(B n).card by omega)
  have h₃ := sum_le_sum h₂
  rw [sum_const,nsmul_eq_mul,← mul_sum] at h₃
  have h₄ := h₃.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (show W ⊆ S from sdiff_subset)
      (fun _ _ _ => Nat.cast_nonneg _)) (by norm_num : (0:ℝ) ≤ 2))
  have he : (W.card:ℝ) + U.card = S.card := by
    exact_mod_cast card_sdiff_add_card_eq_card (show U ⊆ S from filter_subset _ _)
  change (S.card:ℝ) < 2*(U.card:ℝ)
  apply lt_of_mul_lt_mul_left _ hpos.le
  linarith only [mul_lt_mul_of_pos_left hbig hpos,h₁,h₄,congrArg (fun x : ℝ => (K.card:ℝ)*x) he]

end
end SparseCells
