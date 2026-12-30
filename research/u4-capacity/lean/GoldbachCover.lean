import GoldbachTag

/-!
# Uniform capacity bound for small lists of prime divisors
-/

namespace TagCover
open Finset Filter Real ReflectedCounts MaskCapacity PairedAsymptotic
  CharacterTransfer SwapAveraging SemiprimeReduction TagBound TwistLevels TwistStats
open scoped Classical
noncomputable section

def tagged (N : ℕ) (P S : Finset ℕ) :=
  S.filter fun n => ∃ p ∈ P, p ∣ N-n

def covers (N : ℕ) (P S : Finset ℕ) : Prop :=
  ∀ n ∈ S, ∃ p ∈ P, p ∣ N-n

theorem total {N : ℕ} {P S : Finset ℕ} (hs : ∀ n ∈ S, n < N) {B : ℝ}
    (h : ∀ p ∈ P, ReflectedCounts.size N p S ≤ B) :
    ((tagged N P S).card:ℝ) ≤ P.card*B := by
  have sub : tagged N P S ⊆ P.biUnion (fun p => atMod N p S) := by
    intro n hn
    obtain ⟨ha,p,hp,hd⟩ := mem_filter.mp hn
    exact mem_biUnion.mpr ⟨p,hp,(mem_at (hs n ha).le).mpr ⟨ha,hd⟩⟩
  have hh := (card_le_card sub).trans card_biUnion_le
  calc
    _ ≤ ∑ p ∈ P, ReflectedCounts.size N p S := by unfold ReflectedCounts.size; exact_mod_cast hh
    _ ≤ ∑ _p ∈ P, B := sum_le_sum h
    _ = _ := by rw [sum_const,nsmul_eq_mul]

theorem per_list {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ P : Finset ℕ, band N (L N) P →
      ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
        ((tagged N P D).card:ℝ) ≤ P.card*(priceTag C*base N) ∧
        ((tagged N P A).card:ℝ) ≤ P.card*(priceTag C*base N) := by
  filter_upwards [limited hc] with N h
  intro he P hp D A hs ht
  have step (p : ℕ) (hm : p ∈ P) := h he p (hp p hm).1 (hp p hm).2.2.1
    (hp p hm).2.2.2 D A hs ht
  exact ⟨total (fun _ hd => (hs.1 _ hd).2) (fun p h => (step p h).1),
    total (fun _ ha => (hs.2.1 _ ha).2.1) (fun p h => (step p h).2)⟩

theorem full {N : ℕ} {P S : Finset ℕ} (h : covers N P S) : tagged N P S = S :=
  filter_true_of_mem h

theorem one_side {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ P : Finset ℕ, band N (L N) P →
      ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
        covers N P D ∨ covers N P A → (D.card:ℝ) ≤ P.card*(priceTag C*base N) := by
  filter_upwards [per_list hc] with N h
  intro he P hp D A hs ht hh
  obtain ⟨hd,ha⟩ := h he P hp D A hs ht
  rcases hh with hh|hh
  · rwa [full hh] at hd
  rw [hs.2.2.1]
  rwa [full hh] at ha

theorem sharp {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ P : Finset ℕ, band N (L N) P →
      ∀ K : ℝ, (P.card:ℝ) ≤ K*ell N →
      ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
        covers N P D ∨ covers N P A → (D.card:ℝ) ≤ K*priceTag C*scale N := by
  filter_upwards [one_side hc,grow.eventually (eventually_ge_atTop 1)] with N h hl
  intro he P hp K hk D A hs ht hh
  refine (h he P hp D A hs ht hh).trans ((mul_le_mul_of_nonneg_right hk
    (mul_nonneg (positive hc).le (base_nonneg hl))).trans_eq ?_)
  rw [← base_scale]
  unfold ell L
  ring

end
end TagCover
