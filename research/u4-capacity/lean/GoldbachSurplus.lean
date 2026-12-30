import GoldbachPrice

/-!
# Sparse graphs pay for the excess of two selected proportions over one
-/

namespace PartialCover
open Filter Finset Real ClassCapacity ProfileDivisors ProfileTransfer
  SwapAveraging CharacterTransfer SemiprimeReduction MaskCapacity PairedAsymptotic
  ReflectedCounts FractionalCover TwistLevels TwistStats CrossCover Restorable NeighborRows
open scoped Classical
noncomputable section

theorem graph {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ q : ℕ, 1 ≤ q → q ≤ level N → ∀ X Y : Finset ℕ, X ⊆ D → Y ⊆ A →
      ∀ P R, ok N P R →
        (∀ d ∈ X, ∀ a ∈ Y, label N q d = label N q a → joined N P R a) →
        (X.card:ℝ) + Y.card ≤ D.card + NeighborRows.price P R * rate C N + 268 * unitError N := by
  filter_upwards [cut hc,rows_bound hc] with N h hb
  intro he D A hs ht q hq hl X Y hx hy P R hp hcross
  let W := contact N q X (balanced C N A ∩ Y)
  have sub (a : ℕ) (ha : a ∈ W) := mem_inter.mp (contact_iff.mp ha).1
  have hv := hb he A (fun n hn => (hs.2.1 n hn).2.1) W (fun a ha => (sub a ha).1)
  refine (h D A hs ht q hq hl X Y hx hy).trans
    (add_le_add (add_le_add le_rfl (charge_graph
      (fun a ha => (hs.2.1 a (hy (sub a ha).2)).2.1) hp hv ?_)) le_rfl)
  intro a ha
  obtain ⟨d,hd,hda⟩ := (contact_iff.mp ha).2
  exact hcross d hd a (sub a ha).2 hda

theorem price_to_base {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ P R, NeighborRows.admissible N P R →
      ∀ K H : ℝ, edges P R ≤ K*L N → ((loops P R).card:ℝ) ≤ H →
      NeighborRows.price P R * rate C N + 268 * unitError N ≤
        (32*coeff C*(4*K+2*H)+268)*base N := by
  filter_upwards [ProfileSquares.asymptotics] with N hn
  intro P R hp K H hk hh
  have hl := hn.2.1
  have he := hn.2.2.1
  have hpos : 0 < L N := zero_lt_one.trans_le hl
  have h₁ : L N * NeighborRows.price P R ≤ 4*K + 2*H := by
    apply le_of_mul_le_mul_left _ hpos
    linarith only [cost_bound hpos hp,hk,mul_le_mul_of_nonneg_left hh hpos.le]
  have h₂ := mul_le_mul_of_nonneg_right h₁
    (mul_nonneg (show 0 ≤ 32*coeff C from mul_nonneg (by norm_num)
      (coeff_pos hc).le) (base_nonneg hl))
  have h₃ : unitError N ≤ base N := by
    unfold unitError
    change _ ≤ (N:ℝ)*log (log N)/log N^3
    exact (div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by positivity : 0 < log N^3)
      (pow_le_pow_right₀ hl (by decide : 3 ≤ 5))).trans (div_le_div_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) he) (by positivity))
  unfold rate
  linarith only [h₂,h₃]

theorem sparse {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ q : ℕ, 1 ≤ q → q ≤ level N → ∀ X Y : Finset ℕ, X ⊆ D → Y ⊆ A →
      ∀ P R, NeighborRows.admissible N P R →
        (∀ d ∈ X, ∀ a ∈ Y, label N q d = label N q a → joined N P R a) →
        ∀ K H : ℝ, edges P R ≤ K*L N → ((loops P R).card:ℝ) ≤ H →
        (X.card:ℝ) + Y.card ≤ D.card + (32*coeff C*(4*K+2*H)+268)*base N := by
  filter_upwards [graph hc,price_to_base hc,CrossCover.valid] with N hg hb hv
  intro he D A hs ht q hq hl X Y hx hy P R hp hcross K H hk hh
  have ho : ok N P R := by
    intro m hm
    obtain ⟨hm₁,hm₂⟩ := hv P (R m) hp.1 (hp.2 m hm)
    exact ⟨(hp.1 m hm).1.two_le,(mem_Icc.mp (hm₁ hm)).2,hm₂ m hm⟩
  refine (hg he D A hs ht q hq hl X Y hx hy P R ho hcross).trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl (hb P R hp K H hk hh)

end
end PartialCover
