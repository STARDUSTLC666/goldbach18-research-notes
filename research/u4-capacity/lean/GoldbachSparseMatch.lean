import GoldbachBranchTree

/-!
# A nearly complete congruence matching that avoids prescribed partners
-/

namespace SparseMatch
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open CharacterEnergy

def fits (A U : Finset ℕ) (q : ℕ) (F : ℕ → Finset ℕ) (f : ℕ → ℕ) : Prop :=
  Set.InjOn f (U : Set ℕ) ∧ ∀ d ∈ U, f d ∈ A ∧ d ≡ f d [MOD q] ∧ f d ∉ F d

theorem maximal (D A : Finset ℕ) (q : ℕ) (F : ℕ → Finset ℕ) :
    ∃ U ⊆ D, ∃ f, fits A U q F f ∧
    ∀ d ∈ D \ U, ∀ a ∈ A, d ≡ a [MOD q] → a ∉ U.image f → a ∈ F d := by
  let T := D.powerset.filter fun V => ∃ f, fits A V q F f
  have ht : T.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    id,by simp [fits]⟩⟩
  obtain ⟨U,hu,hmax⟩ := exists_max_image T Finset.card ht
  obtain ⟨hd,f,hf⟩ := mem_filter.mp hu
  have hs := mem_powerset.mp hd
  refine ⟨U,hs,f,hf,?_⟩
  intro d hd' a ha he ha'
  by_contra hbad
  obtain ⟨hd',hn⟩ := mem_sdiff.mp hd'
  let g (n : ℕ) := if n = d then a else f n
  have hg (n : ℕ) (h : n ∈ U) : g n = f n := ite_eq_right (show n ≠ d from fun hh => hn (hh ▸ h))
  have gd : g d = a := ite_eq_left (Eq.refl d)
  have hi : Set.InjOn g (insert d U : Finset ℕ) := by
    rw [coe_insert,Set.injOn_insert (show d ∉ (U : Set ℕ) from hn)]
    constructor
    · intro x hx y hy h
      exact hf.1 hx hy ((hg x hx).symm.trans (h.trans (hg y hy)))
    · rintro ⟨x,hx,hh⟩
      exact ha' (mem_image.mpr ⟨x,hx,(hg x hx).symm.trans (hh.trans gd)⟩)
  have hm : insert d U ∈ T := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hd' hs),g,hi,?_⟩
    intro x hx
    rcases mem_insert.mp hx with h|h
    · rw [h,gd]
      exact ⟨ha,he,hbad⟩
    rw [hg x h]
    exact hf.2 x h
  have hh := hmax _ hm
  rw [card_insert_of_notMem hn] at hh
  omega

theorem residue {D A U : Finset ℕ} {q K : ℕ} {F : ℕ → Finset ℕ} {f : ℕ → ℕ}
    (hF : ∀ d, (F d).card ≤ K) (hs : U ⊆ D) (hf : fits A U q F f)
    (hmax : ∀ d ∈ D \ U, ∀ a ∈ A, d ≡ a [MOD q] → a ∉ U.image f → a ∈ F d)
    (r : ℕ) :
    ((fiber q r (D \ U)).card:ℝ) ≤ |gapAt q D A r| + K := by
  rcases eq_empty_or_nonempty (fiber q r (D \ U)) with h|⟨d,hd⟩
  · rw [h,card_empty,Nat.cast_zero]; positivity
  obtain ⟨hd,hr⟩ := mem_filter.mp hd
  have hu : fiber q r U ⊆ fiber q r D := filter_subset_filter _ hs
  have he : fiber q r (D \ U) = fiber q r D \ fiber q r U := by
    ext n
    simp only [fiber,Finset.mem_sdiff,mem_filter]
    tauto
  have h₁ : (fiber q r (D \ U)).card + (fiber q r U).card = (fiber q r D).card := by
    rw [he,card_sdiff_add_card_eq_card hu]
  have hsub : fiber q r A ⊆ (fiber q r U).image f ∪ F d := by
    intro a ha
    obtain ⟨ha,ha'⟩ := mem_filter.mp ha
    by_cases h : a ∈ U.image f
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      have hr' : x % q = f x % q := (hf.2 x hx).2.1
      exact mem_union_left _ (mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hr'.trans ha'⟩,rfl⟩)
    exact mem_union_right _ (hmax d hd a ha (hr.trans ha'.symm) h)
  have h₂ : (fiber q r A).card ≤ (fiber q r U).card + K :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le (hF d)))
  have hx : ((fiber q r (D \ U)).card:ℝ) + (fiber q r A).card ≤ (fiber q r D).card + (K:ℝ) :=
    by exact_mod_cast (show (fiber q r (D \ U)).card + (fiber q r A).card ≤
      (fiber q r D).card + K by omega)
  unfold gapAt
  linarith only [hx,le_abs_self (((fiber q r D).card:ℝ)-(fiber q r A).card)]

theorem exists_matching {N q K : ℕ} {C : ℝ} {D A : Finset ℕ}
    (hc : 0 ≤ C) (hl : 1 ≤ log N) (hs : Shape N D A) (ht : Tests C N D A)
    (hq : 0 < q) (hq' : (q:ℝ) ≤ sqrt N)
    (F : ℕ → Finset ℕ) (hF : ∀ d, (F d).card ≤ K) :
    ∃ U ⊆ D, ∃ f, fits A U q F f ∧
      ((D \ U).card:ℝ) ≤ 4*sqrt q*tolerance C N + q*K := by
  obtain ⟨U,hU,f,hf,hm⟩ := maximal D A q F
  refine ⟨U,hU,f,hf,?_⟩
  have hh := sum_le_sum (s:=range q) (fun r _ => residue hF hU hf hm r)
  have he : (∑ r ∈ range q, ((fiber q r (D \ U)).card:ℝ)) = (D \ U).card := by
    have h (n : ℕ) (_ : n ∈ D \ U) : n % q ∈ range q := mem_range.mpr (Nat.mod_lt _ hq)
    simpa only [fiber,sum_const,nsmul_eq_mul,mul_one] using
      sum_fiberwise_of_maps_to (g:=fun n => n % q) h (fun _ => (1:ℝ))
  rw [he,sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at hh
  exact hh.trans (add_le_add (RootTransfer.variation hc hl hs ht hq hq') le_rfl)

end
end SparseMatch
