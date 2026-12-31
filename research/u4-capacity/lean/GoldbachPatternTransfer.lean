import GoldbachPatternAtoms

/-!
# Choose the retained set once per modulus, before choosing which primes to observe

Pair the deletions with balanced additions carrying the same residue and the
same full small-prime part. A retained deletion and its partner agree on the
support inside every eligible prime set simultaneously.
-/

namespace PatternTransfer
open Filter Finset Real SwapAveraging CharacterTransfer ProfileDivisors ProfileTransfer
  PatternAtoms PatternLaw ClassCapacity MaskAverage CleanRows
open scoped Classical
noncomputable section

def keptD (N : ℕ) (V : Finset ℕ) := V.filter fun d => part N (N-d) ≤ level N

def regular (C : ℝ) (N q : ℕ) (R : Finset ℕ) : Prop :=
  ∀ W : Finset ℕ, legal N q W →
    (∀ n ∈ R, sample N q W n ∈ space q W) ∧
    ∀ v ∈ space q W, ((PatternAtoms.fiber N q W v R).card:ℝ) ≤
      128 * coeff C * volume N * atom q W v

theorem agreement {N q d a : ℕ} {W : Finset ℕ} (h : legal N q W)
    (hd : d < N) (ha : a < N) (hl : label N q d = label N q a) :
    sample N q W d = sample N q W a := by
  obtain ⟨hu,hv⟩ := same_divisors hd ha hl
  refine Prod.ext hu ?_
  change hits N W d = hits N W a
  ext p
  by_cases hp : p ∈ W
  · have hsub : p.primeFactors ⊆ (small N).primesLE := by
      rw [(good_of h _ hp).primeFactors]
      exact singleton_subset_iff.mpr (h.1 hp)
    simp only [hits,mem_filter,hv p hsub]
  simp [hits,hp]

theorem trimmed {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ V ⊆ D, ((D \ V).card:ℝ) ≤ 268 * unitError N →
    (((D ∪ A) \ (keptD N V ∪ shortSet C N A)).card:ℝ) ≤ 534 * unitError N := by
  filter_upwards [ProfileTypical.long_bound,payment hc] with N h hp
  intro D A hs ht V _ hv
  have hsub : (D ∪ A) \ (keptD N V ∪ shortSet C N A) ⊆
      ((D \ V) ∪ ProfileTypical.long N D) ∪
      ((A \ balanced C N A) ∪ ProfileTypical.long N A) := by
    unfold keptD shortSet ProfileTypical.long
    grind
  have h₁ := card_le_card hsub
  have h₂ := h₁.trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)))
  have hu := Nat.cast_le (α:=ℝ) |>.mpr h₂
  push_cast at hu
  linarith only [hu,hv,h D (fun _ hd => (hs.1 _ hd).2),h A (fun _ ha => (hs.2.1 _ ha).2.1),
    hp.2 D A hs ht]

theorem uniform {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ q : ℕ, 1 ≤ q → q ≤ level N →
      ∃ R ⊆ D ∪ A, (((D ∪ A) \ R).card:ℝ) ≤ 534 * unitError N ∧ regular C N q R := by
  filter_upwards [ProfileMatching.matching hc,trimmed hc,PatternAtoms.bound hc,
    ClassParameters.range_bound hc] with N hm htrim hb hr
  intro he D A hs ht q hq hQ
  obtain ⟨f,hf,V,hv,hl,hm'⟩ := hm q hq hQ D A hs ht
  let U := keptD N V
  let B := shortSet C N A
  have hu : U ⊆ D := (filter_subset _ _).trans hv
  have hB : B ⊆ A := fun _ h => (SemiprimeReduction.mem_core.mp (mem_filter.mp h).1).1
  have ha : ∀ n ∈ A, n < N := fun _ h => (hs.2.1 _ h).2.1
  refine ⟨U ∪ B,union_subset_union hu hB,htrim D A hs ht V hv hl,fun W hw => ?_⟩
  have hi (n : ℕ) (hn : n ∈ B) := inside hr.1 (mem_filter.mp hn).1 hq hQ W
  have pair (d : ℕ) (hd : d ∈ U) : f d ∈ B ∧ sample N q W d = sample N q W (f d) := by
    obtain ⟨h₀,h₁⟩ := mem_filter.mp hd
    obtain ⟨h₂,h₃⟩ := hm' d h₀
    have h₄ := congrArg Prod.snd h₃
    change part N (N-d) = part N (N-f d) at h₄
    refine ⟨mem_filter.mpr ⟨h₂,h₄ ▸ h₁⟩,agreement hw (hs.1 _ (hu hd)).2 ?_ h₃⟩
    exact ha _ (SemiprimeReduction.mem_core.mp h₂).1
  constructor
  · intro n h
    rcases mem_union.mp h with h'|h'
    · rw [(pair _ h').2]
      exact hi _ (pair _ h').1
    exact hi _ h'
  intro v hv'
  let F := PatternAtoms.fiber N q W v
  have hd : (F U).card ≤ (F B).card := by
    apply card_le_card_of_injOn f
    · intro d h
      obtain ⟨hh,hs'⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨(pair _ hh).1,(pair _ hh).2.symm.trans hs'⟩
    exact hf.injOn.mono fun _ h => hu (mem_filter.mp h).1
  have hc' : (F (U ∪ B)).card ≤ (F B).card + (F B).card := by
    have hsub : F (U ∪ B) ⊆ F U ∪ F B := by unfold F PatternAtoms.fiber; grind
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add hd le_rfl))
  have h₁ := Nat.cast_le (α:=ℝ) |>.mpr hc'
  rw [Nat.cast_add] at h₁
  have h₂ : ((F B).card:ℝ) ≤ 64 * coeff C * volume N * atom q W v := hb he q hq hQ W hw A ha v hv'
  exact h₁.trans ((add_le_add h₂ h₂).trans_eq (by ring))

end
end PatternTransfer
