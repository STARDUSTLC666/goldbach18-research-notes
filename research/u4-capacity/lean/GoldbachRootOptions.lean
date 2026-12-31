import GoldbachRootResidues

/-!
# Many candidates per retained vertex, through the full range of moduli
-/

namespace RootOptions
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open RootLengths

def index (N q : ℕ) := if LongProfile.allowed N q then N else 0

def count (A : Finset ℕ) (M q : ℕ) (v : ℕ × ℕ) :=
  (A.filter fun a => label M q a = v).card

def reliable (C : ℝ) (M N q : ℕ) (D A : Finset ℕ) (V : Finset ℕ) (g : ℕ → ℕ) : Prop :=
  V ⊆ D ∧ ((D \ V).card:ℝ) ≤ 670 * log N * unitError N ∧
  Set.InjOn g (V : Set ℕ) ∧ ∀ d ∈ V,
    (g d ∈ balanced C N A ∧ label M q d = label M q (g d)) ∧
    2 * (LongPacking.list N).card ≤ count (balanced C N A) M q (label M q d)

theorem trim {q N : ℕ} (hq : q ∈ moduli N)
    (hc : LongPacking.roomFor N (LongPacking.list N))
    {V U : Finset ℕ} {g : ℕ → ℕ} (hi : Set.InjOn g (V : Set ℕ))
    (hg : ∀ d ∈ V, g d ∈ U ∧ label 0 q d = label 0 q (g d)) :
    ∃ W ⊆ V, ((V \ W).card:ℝ) ≤ unitError N ∧
      ∀ d ∈ W, 2 * (LongPacking.list N).card ≤ count U 0 q (label 0 q d) := by
  let K := (LongPacking.list N).card
  let T := ((range q).image (fun r => (r,part 0 0))).filter fun v => count U 0 q v < 2*K
  have ht : T.card ≤ q := (card_filter_le _ _).trans (card_image_le.trans_eq (card_range _))
  have h₁ : ((cell 0 q T U).card:ℝ) ≤ unitError N := by
    rw [← ProfileVariation.count_sum]
    have h (v : ℕ × ℕ) (hv : v ∈ T) : ProfileVariation.countAt 0 q U v ≤ 2 * (K:ℝ) := by
      change (count U 0 q v : ℝ) ≤ _
      exact_mod_cast (mem_filter.mp hv).2.le
    refine (sum_le_sum h).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_comm]
    exact (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr ht).trans (valid hq).2)
      (by positivity)).trans hc
  refine ⟨V \ cell 0 q T V,sdiff_subset,?_,?_⟩
  · have hb : V \ (V \ cell 0 q T V) ⊆ cell 0 q T V := by grind
    have he : (cell 0 q T V).card ≤ (cell 0 q T U).card := by
      apply card_le_card_of_injOn g _ (hi.mono (fun _ h => (mem_filter.mp h).1))
      intro d hd
      obtain ⟨hd',hm⟩ := mem_filter.mp hd
      obtain ⟨hu,hl⟩ := hg d hd'
      exact mem_filter.mpr ⟨hu,hl ▸ hm⟩
    exact (Nat.cast_le.mpr ((card_le_card hb).trans he)).trans h₁
  · intro d hd
    obtain ⟨hd',hh⟩ := Finset.mem_sdiff.mp hd
    apply le_of_not_gt
    intro h
    refine hh (mem_filter.mpr ⟨hd',mem_filter.mpr ⟨?_,h⟩⟩)
    exact mem_image.mpr ⟨d % q,mem_range.mpr (Nat.mod_lt _ (valid hq).1),
      (RootResidues.pure q d).symm⟩

theorem feasible {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ q ∈ moduli N, ∃ V g, reliable C (index N q) N q D A V g := by
  filter_upwards [LongMatching.plentiful hc,RootResidues.events hc,LongPacking.capacity,
    ProfileSquares.asymptotics] with N h hp hfit hn
  intro D A hs ht q hq
  have h₁ := (valid hq).1
  unfold index
  split
  next hl =>
    obtain ⟨f,hf,V,hv,hb,hm⟩ := h q h₁ hl D A hs ht
    refine ⟨V,f,hv,hb,hf.injOn.mono (fun _ h => hv h),fun d hd => ?_⟩
    obtain ⟨ha,he,hu,hv'⟩ := hm d hd
    exact ⟨⟨ha,he⟩,LongPacking.available hfit.2 h₁ hl (hs.1 d (hv hd)).2 hu hv'⟩
  next =>
    have hu : 0 ≤ unitError N := by
      have := hn.2.1
      unfold unitError
      positivity
    obtain ⟨V,hv,hb,g,hi,hg⟩ := RootResidues.hall (N:=N)
      (fun a ha => (hs.2.1 a (mem_core.mp ha).1).2.1) (by positivity) (hp q hq D A hs ht)
    obtain ⟨W,hw,hl,hm⟩ := trim hq hfit.2 hi hg
    refine ⟨W,g,hw.trans hv,?_,hi.mono (fun _ h => hw h),
      fun d hd => ⟨hg d (hw hd),hm d hd⟩⟩
    have ha : ((D \ W).card:ℝ) ≤ ((D \ V).card:ℝ) + (V \ W).card := by
      have hh : D \ W ⊆ (D \ V) ∪ (V \ W) := by grind
      exact_mod_cast (card_le_card hh).trans (card_union_le _ _)
    linarith only [ha,hl,hb,hu,le_mul_of_one_le_left hu hn.2.1]

end
end RootOptions
