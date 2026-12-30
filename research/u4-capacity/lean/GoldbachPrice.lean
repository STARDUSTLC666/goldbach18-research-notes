import GoldbachContact

/-!
# Charging only the elements left in both selected families
-/

namespace PartialCover
open Filter Finset Real ClassCapacity ProfileDivisors ProfileTransfer
  SwapAveraging CharacterTransfer SemiprimeReduction MaskCapacity PairedAsymptotic
  ReflectedCounts FractionalCover TwistLevels TwistStats CrossCover Restorable NeighborRows
open scoped Classical
noncomputable section

theorem charge {N : ℕ} {W : Finset ℕ} {B : ℝ}
    (hb : ∀ m ∈ rows N, (m.totient:ℝ)*ReflectedCounts.size N m W ≤ B)
    (m : ℕ) (hm : m ∈ rows N) :
    ReflectedCounts.size N m W ≤ 1 / (m.totient:ℝ) * B := by
  have ht := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.totient_pos.mpr (mem_Icc.mp hm).1)
  rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ ht,mul_comm]
  exact hb m hm

theorem fractional {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ q : ℕ, 1 ≤ q → q ≤ level N → ∀ X Y : Finset ℕ, X ⊆ D → Y ⊆ A →
        ∀ w : ℕ → ℝ, (∀ m ∈ rows N, 0 ≤ w m) →
        (∀ d ∈ X, ∀ a ∈ Y, label N q d = label N q a → 1 ≤ credit N w a) →
        (X.card:ℝ) + Y.card ≤ D.card + cost N w * rate C N + 268 * unitError N := by
  filter_upwards [cut hc,rows_bound hc] with N h hb
  intro he D A hs ht q hq hl X Y hx hy w hw hcross
  let W := contact N q X (balanced C N A ∩ Y)
  have sub (a : ℕ) (ha : a ∈ W) := mem_inter.mp (contact_iff.mp ha).1
  have hv := hb he A (fun n hn => (hs.2.1 n hn).2.1) W (fun a ha => (sub a ha).1)
  have hd : FractionalCover.full N w W := by
    intro a ha
    obtain ⟨d,hd,hda⟩ := (contact_iff.mp ha).2
    exact hcross d hd a (sub a ha).2 hda
  refine (h D A hs ht q hq hl X Y hx hy).trans
    (add_le_add (add_le_add le_rfl ?_) le_rfl)
  change (W.card:ℝ) ≤ _
  rw [← complete hd]
  refine (FractionalCover.count w (fun a ha => (hs.2.1 a (hy (sub a ha).2)).2.1)).trans ?_
  unfold score cost
  rw [sum_mul]
  refine sum_le_sum fun m hm => (mul_le_mul_of_nonneg_left (charge hv m hm) (hw m hm)).trans_eq ?_
  ring

def joined (N : ℕ) (P : Finset ℕ) (R : ℕ → Finset ℕ) (a : ℕ) :=
  ∃ p ∈ P, p ∣ N-a ∧ ∃ r ∈ R p, r ∣ N-a

theorem charge_graph {N : ℕ} {W P : Finset ℕ} {R : ℕ → Finset ℕ} {B : ℝ}
    (hv : ∀ a ∈ W, a < N) (hp : ok N P R)
    (hb : ∀ m ∈ rows N, (m.totient:ℝ)*ReflectedCounts.size N m W ≤ B)
    (h : ∀ a ∈ W, joined N P R a) : (W.card:ℝ) ≤ price P R * B := by
  let U := fun p : ℕ => (R p).biUnion (fun r => atMod N (Nat.lcm p r) W)
  have hw : W ⊆ P.biUnion U := by
    intro a ha
    obtain ⟨p,hp',hd,r,hr,he⟩ := h a ha
    exact mem_biUnion.mpr ⟨p,hp',mem_biUnion.mpr ⟨r,hr,
      (mem_at (hv a ha).le).mpr ⟨ha,Nat.lcm_dvd hd he⟩⟩⟩
  have ht : (W.card:ℝ) ≤ ∑ p ∈ P, ((U p).card:ℝ) := by
    exact_mod_cast (card_le_card hw).trans card_biUnion_le
  unfold NeighborRows.price
  rw [sum_mul]
  refine ht.trans (sum_le_sum fun p h' => ?_)
  rw [sum_mul]
  have h₁ : ((U p).card:ℝ) ≤ ∑ r ∈ R p, ReflectedCounts.size N (Nat.lcm p r) W := by
    unfold U ReflectedCounts.size
    exact_mod_cast card_biUnion_le
  exact h₁.trans (sum_le_sum fun r hr => charge hb _ ((hp p h').2.2 r hr))

end
end PartialCover
