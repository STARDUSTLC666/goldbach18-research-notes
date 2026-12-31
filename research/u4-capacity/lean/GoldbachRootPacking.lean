import GoldbachRootMenu

/-!
# Disjoint matchings for every tested modulus, up to and including the endpoint
-/

namespace RootPacking
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open PackingMenu RootMenu RootLengths

def error (N : ℕ) := 671 * log N * unitError N

def packed (C : ℝ) (N : ℕ) (D A : Finset ℕ) (P : ℕ → Finset Edge) : Prop :=
  ((moduli N) : Set ℕ).PairwiseDisjoint P ∧
  ∀ q ∈ moduli N, matching C N q D A (P q) ∧ (D.card:ℝ) ≤ (P q).card + error N

theorem simultaneous {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∃ P, packed C N D A P := by
  filter_upwards [supply hc,overlap,RootLengths.margin,ProfileSquares.asymptotics,
    LongPacking.capacity] with N h hsparse hm hn hk
  intro D A hs ht
  choose! F hF hd using h D A hs ht
  have hD : D ⊆ range N := fun d hd => mem_range.mpr (hs.1 _ hd).2
  have hsize (q : ℕ) (hq : q ∈ moduli N) (i : ℕ) (hi : i ∈ LongPacking.list N) :
      ((F q i).card:ℝ) ≤ N := Nat.cast_le.mpr (((edge_bound (hF q hq i hi).1).trans
        (card_le_card hD)).trans_eq (card_range _))
  have hdeg (e : Edge) :
      (((moduli N).filter fun q => e ∈ pool F (LongPacking.list N) q).card:ℝ) ≤ repetitions N := by
    let I := (moduli N).filter fun q => e ∈ pool F (LongPacking.list N) q
    rcases I.eq_empty_or_nonempty with h₀|⟨q,hq⟩
    · change (I.card:ℝ) ≤ _
      rw [h₀,card_empty,Nat.cast_zero]
      exact (exp_pos _).le
    have he (r : ℕ) (hr : r ∈ I) : validPair C N r D A e := by
      obtain ⟨hr₀,hr₁⟩ := mem_filter.mp hr
      obtain ⟨i,hi,he⟩ := mem_biUnion.mp hr₁
      exact (hF r hr₀ i hi).1.2.2 e he
    have hv := he q hq
    refine le_trans ?_ (hsparse D A hs _ hv.1 _ (mem_core.mp hv.2.1).1)
    exact Nat.cast_le.mpr (card_le_card fun r hr =>
      mem_filter.mpr ⟨(mem_filter.mp hr).1,(he r hr).2.2.1⟩)
  have hne : (LongPacking.list N).Nonempty := card_pos.mp (by rw [LongPacking.size]; exact hk.1)
  have hT : 1 ≤ repetitions N :=
    Real.one_le_exp_iff.mpr (div_nonneg (Real.log_natCast_nonneg N) (by norm_num))
  let M : Menu := ⟨moduli N,LongPacking.list N,F,N,repetitions N,hne,Nat.cast_nonneg _,hT,hsize,hd,hdeg⟩
  have he : 0 ≤ unitError N := by
    have := hn.2.1
    unfold unitError
    positivity
  obtain ⟨P,hP,hP'⟩ := M.select (E:=unitError N) ⟨he,hm⟩
  refine ⟨P,hP,fun q hq => ?_⟩
  obtain ⟨i,hi,hu,hb⟩ := hP' q hq
  change P q ⊆ F q i at hu
  change ((F q i \ P q).card:ℝ) ≤ _ at hb
  obtain ⟨hmatch,hleft⟩ := hF q hq i hi
  refine ⟨RootMenu.restrict hmatch hu,?_⟩
  have hcard : ((F q i \ P q).card:ℝ) + (P q).card = (F q i).card := by
    exact_mod_cast card_sdiff_add_card_eq_card hu
  unfold error
  linarith only [hcard,hleft,hb,le_mul_of_one_le_left he hn.2.1]

theorem meaning {C : ℝ} {N : ℕ} {D A : Finset ℕ} {P : ℕ → Finset Edge}
    (hs : Shape N D A) (hp : packed C N D A P) {q d a : ℕ} (hq : q ∈ moduli N)
    (he : (d,a) ∈ P q) :
    d ∈ D ∧ a ∈ A ∧ central (C+1) N a ∧ d ≡ a [MOD q] ∧
      (LongProfile.allowed N q → ∀ m : ℕ, m.primeFactors ⊆ (small N).primesLE →
        (m ∣ N-d ↔ m ∣ N-a)) := by
  obtain ⟨hd,ha,hr,ht⟩ := (hp.2 q hq).1.2.2 _ he
  obtain ⟨ha',hc⟩ := mem_core.mp ha
  exact ⟨hd,ha',hc,hr,fun hl => (same_divisors (q:=q)
    (hs.1 _ hd).2 (hs.2.1 _ ha').2.1 (Prod.ext hr (ht hl))).2⟩

end
end RootPacking
