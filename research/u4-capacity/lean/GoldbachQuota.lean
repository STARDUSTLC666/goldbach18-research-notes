import GoldbachGain
import GoldbachVanishing

/-!
# Two adaptive lists, a variable overlap budget and a coverage quota
-/

namespace PartialCover
open Filter Finset Real ClassCapacity ProfileDivisors ProfileTransfer
  SwapAveraging CharacterTransfer SemiprimeReduction MaskCapacity PairedAsymptotic
  ReflectedCounts FractionalCover TwistLevels TwistStats CrossCover Restorable NeighborRows
  PairedBound MarkedSwap FixedCapacity Pinpoint SmoothWindow MovingExponent
open scoped Classical
noncomputable section

def lists (k N : ℕ) (δ : ℝ) (D A : Finset ℕ) :=
  ∃ P Q, band N (L N) P ∧ band N (L N) Q ∧
    (P.card:ℝ)*Q.card ≤ L N ∧ (P ∩ Q).card ≤ 2*k+1 ∧
    (1/2+δ)*(D.card:ℝ) ≤ cardinal N P D ∧ (1/2+δ)*(A.card:ℝ) ≤ cardinal N Q A

theorem extra {U V P Q : Finset ℕ} {k : ℕ}
    (h₁ : (U \ P).card ≤ k) (h₂ : (V \ Q).card ≤ k) (h₃ : (P ∩ Q).card ≤ 1) :
    (U ∩ V).card ≤ 2*k+1 := by
  have h : U ∩ V ⊆ (U \ P) ∪ (V \ Q) ∪ (P ∩ Q) := by
    intro x hx
    simp only [Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter] at hx ⊢
    tauto
  have h' := (card_le_card h).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) le_rfl))
  omega

theorem make_lists {N k : ℕ} {T D A : Finset ℕ} {δ : ℝ}
    (hp : band N (L N) T) (ht : T.Nonempty) (hl : (T.card:ℝ)^2 ≤ L N)
    (hd : TagCover.covers N T D) (ha : TagCover.covers N T A)
    (hδ : δ ≤ 1/4) (hk : 4*(T.card:ℝ)*δ ≤ k) :
    lists k N δ D A := by
  obtain ⟨P,hP,Q,hQ,hc,h₁,h₂⟩ := bisect hd ha
  obtain ⟨U,hu,h₃,h₄⟩ := quota hd ht hP h₁ hδ hk
  obtain ⟨V,hv,h₅,h₆⟩ := quota ha ht hQ h₂ hδ hk
  refine ⟨U,V,fun p hh => hp p (hu hh),fun p hh => hp p (hv hh),?_,
    extra h₃ h₅ hc,h₄,h₆⟩
  rw [sq] at hl
  exact (mul_le_mul (Nat.cast_le.mpr (card_le_card hu)) (Nat.cast_le.mpr (card_le_card hv))
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans hl

def allowed (k : ℕ → ℕ) := ∀ᶠ N : ℕ in atTop, 1 ≤ k N ∧ (k N:ℝ) ≤ ell N

def capacity (C : ℕ → ℝ) (k : ℕ → ℕ) (δ : ℕ → ℝ) :=
  ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ, Shape N D A →
    Tests (C N) N D A → pureBox N D A → lists (k N) N (δ N) D A → (D.card:ℝ) ≤ B*scale N

def separated (k : ℕ → ℕ) (δ : ℕ → ℝ) :=
  ∃ b : ℝ, 0 < b ∧ ∀ᶠ N : ℕ in atTop, Even N → ¬ represented N →
    b*(k N:ℝ) ≤ ell N*δ N

theorem short_tables {M : ℝ} (hm : 1 ≤ M) :
    ∀ᶠ N : ℕ in atTop, ∀ T, exactSize N M T →
      T.Nonempty ∧ (T.card:ℝ)^2 ≤ L N ∧ (T.card:ℝ) ≤ M*ell N := by
  filter_upwards [logpower 2 (M^2),grow₂.eventually (eventually_ge_atTop 1)] with N h he
  intro T ht
  have h₁ := one_le_mul_of_one_le_of_one_le hm he
  have h₂ : (T.card:ℝ) ≤ M*ell N := by rw [ht.2]; exact Nat.floor_le (zero_le_one.trans h₁)
  rw [← mul_pow] at h
  refine ⟨card_pos.mp ?_,(pow_le_pow_left₀ (Nat.cast_nonneg _) h₂ _).trans h,h₂⟩
  rw [ht.2]
  exact Nat.floor_pos.mpr h₁

end
end PartialCover
