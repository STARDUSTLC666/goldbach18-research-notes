import GoldbachRootPacking

/-!
# A fractional cover inequality with one charge per distinct pair
-/

namespace RootCost
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open RootLengths PackingMenu RootMenu RootPacking PairedAsymptotic

def piece (P : ℕ → Finset Edge) (U : Finset ℕ) (q : ℕ) := (P q).filter fun e => e.1 ∈ U

theorem available {C : ℝ} {N q : ℕ} {D A U : Finset ℕ} {P : ℕ → Finset Edge}
    (hp : packed C N D A P) (hu : U ⊆ D) (hq : q ∈ moduli N) :
    (U.card:ℝ) ≤ (piece P U q).card + RootPacking.error N := by
  obtain ⟨hm,hb⟩ := hp.2 q hq
  have h₁ : (P q \ piece P U q).card ≤ (D \ U).card := by
    apply card_le_card_of_injOn Prod.fst _ (hm.1.mono (fun _ h => (Finset.mem_sdiff.mp h).1))
    intro e he
    obtain ⟨he',hn⟩ := Finset.mem_sdiff.mp he
    exact Finset.mem_sdiff.mpr ⟨(hm.2.2 e he').1,fun h => hn (mem_filter.mpr ⟨he',h⟩)⟩
  have hs : piece P U q ⊆ P q := filter_subset _ _
  have h₂ : ((P q \ piece P U q).card:ℝ) + (piece P U q).card = (P q).card := by
    exact_mod_cast card_sdiff_add_card_eq_card hs
  have h₃ : ((D \ U).card:ℝ) + U.card = D.card := by exact_mod_cast card_sdiff_add_card_eq_card hu
  linarith only [h₂,h₃,hb,Nat.cast_le (α:=ℝ) |>.mpr h₁]

structure Prices where
  x : ℕ → ℕ → ℝ
  y : ℕ → ℕ → ℝ
  z : Edge → ℝ
  hx : ∀ q d, 0 ≤ x q d
  hy : ∀ q a, 0 ≤ y q a
  hz : ∀ e, 0 ≤ z e

def covers (C : ℝ) (N : ℕ) (U A I : Finset ℕ) (p : Prices) :=
  ∀ q ∈ I, ∀ e : Edge, validPair C N q U A e → 1 ≤ p.x q e.1 + p.y q e.2 + p.z e

def cost (C : ℝ) (N : ℕ) (U A I : Finset ℕ) (p : Prices) :=
  (∑ q ∈ I, ((∑ d ∈ U, p.x q d) + ∑ a ∈ balanced C N A, p.y q a)) +
  ∑ e ∈ U ×ˢ balanced C N A, p.z e

theorem per_round {C : ℝ} {N : ℕ} {D A I U : Finset ℕ} {P : ℕ → Finset Edge} {p : Prices}
    (hp : packed C N D A P) (hu : U ⊆ D) (hi : I ⊆ moduli N)
    (hc : covers C N U A I p) (q : ℕ) (hq : q ∈ I) :
    (U.card:ℝ) ≤ ((∑ d ∈ U, p.x q d) + ∑ a ∈ balanced C N A, p.y q a) +
      (∑ e ∈ piece P U q, p.z e) + RootPacking.error N := by
  have hm := (hp.2 q (hi hq)).1
  have hsub : piece P U q ⊆ P q := filter_subset _ _
  have hpair (e : Edge) (he : e ∈ piece P U q) : validPair C N q U A e :=
    ⟨(mem_filter.mp he).2,(hm.2.2 e (hsub he)).2⟩
  have hx : (∑ e ∈ piece P U q, p.x q e.1) ≤ ∑ d ∈ U, p.x q d :=
    sum_le_sum_of_injOn Prod.fst (hm.1.mono (fun _ h => hsub h))
      (image_subset_iff.mpr (fun e h => (hpair e h).1)) (fun _ _ => le_rfl) (fun d _ _ => p.hx _ d)
  have hy : (∑ e ∈ piece P U q, p.y q e.2) ≤ ∑ a ∈ balanced C N A, p.y q a :=
    sum_le_sum_of_injOn Prod.snd (hm.2.1.mono (fun _ h => hsub h))
      (image_subset_iff.mpr (fun e h => (hpair e h).2.1)) (fun _ _ => le_rfl) (fun a _ _ => p.hy _ a)
  have hh := sum_le_sum fun e he => hc q hq e (hpair e he)
  rw [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,sum_add_distrib] at hh
  exact (available hp hu (hi hq)).trans
    (add_le_add (hh.trans (add_le_add (add_le_add hx hy) le_rfl)) le_rfl)

theorem fractional {C : ℝ} {N : ℕ} {D A I U : Finset ℕ} {P : ℕ → Finset Edge} {p : Prices}
    (hp : packed C N D A P) (hu : U ⊆ D) (hi : I ⊆ moduli N)
    (hc : covers C N U A I p) :
    (I.card:ℝ) * U.card ≤ cost C N U A I p + I.card * RootPacking.error N := by
  have hd : (I : Set ℕ).PairwiseDisjoint (piece P U) :=
    fun _ h _ h' he => (hp.1 (hi h) (hi h') he).mono (filter_subset _ _) (filter_subset _ _)
  have hs : I.biUnion (piece P U) ⊆ U ×ˢ balanced C N A := by
    intro e he
    obtain ⟨q,hq,h⟩ := mem_biUnion.mp he
    obtain ⟨hv,hd'⟩ := mem_filter.mp h
    exact mem_product.mpr ⟨hd',((hp.2 q (hi hq)).1.2.2 e hv).2.1⟩
  have h := sum_le_sum (per_round hp hu hi hc)
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,
    ← sum_biUnion hd] at h
  exact h.trans (add_le_add (add_le_add le_rfl
    (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => p.hz _))) le_rfl)

end
end RootCost
