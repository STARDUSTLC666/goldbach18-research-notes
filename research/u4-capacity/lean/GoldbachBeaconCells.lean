import GoldbachCensusGap

/-!
# A single residue class for each squarefree modulus
-/

namespace BeaconCells
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PeriodicSieve PrimeFamilies
open scoped Classical Topology ComplexConjugate
noncomputable section

open FanFactor SignalLift

def congruent (N q : ℕ) (S : Finset ℕ) := S.filter fun n => n*n ≡ n*N [MOD q]

def quiet (N Q : ℕ) (D A : Finset ℕ) (H : ℝ) : Prop :=
  ∀ q : ℕ, 0 < q → q ≤ Q → Squarefree q → N.Coprime q →
    |((fiber q (N % q) D).card:ℝ) - (fiber q (N % q) A).card| ≤ H

variable {C H : ℝ} {N Q q : ℕ} {D A : Finset ℕ}

theorem units {a b : ℕ} (he : a ≡ b [MOD q]) (ha : a.Coprime q) : b.Coprime q := by
  by_contra hb
  obtain ⟨p,hp,hd,hq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hb
  have hh := (he.of_dvd hq).trans (Nat.modEq_zero_iff_dvd.mpr hd)
  exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,Nat.modEq_zero_iff_dvd.mp hh,hq⟩ ha

theorem in_cell (N q : ℕ) (S : Finset ℕ) :
    fiber q (N % q) S ⊆ congruent N q S := by
  intro n hn
  obtain ⟨hn,he⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hn,Nat.ModEq.mul_left n (show n ≡ N [MOD q] from he)⟩

theorem split (N q : ℕ) (S : Finset ℕ) :
    (congruent N q S).card ≤
      (if N.Coprime q then (fiber q (N % q) S).card else 0) + (losses q S).card := by
  let U := if N.Coprime q then fiber q (N % q) S else ∅
  have h : congruent N q S ⊆ U ∪ losses q S := by
    intro n hn
    obtain ⟨hn,he⟩ := mem_filter.mp hn
    by_cases h : n.Coprime q
    · have he' := Nat.ModEq.cancel_left_of_coprime h.symm he
      exact mem_union_left _ (by
        rw [show U = fiber q (N % q) S from ite_eq_left (units he' h)]
        exact mem_filter.mpr ⟨hn,he'⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hn,h⟩)
  have he : U.card = if N.Coprime q then (fiber q (N % q) S).card else 0 := by
    unfold U
    split <;> simp
  rw [← he]
  exact (card_le_card h).trans (card_union_le _ _)

theorem compare (hs : Shape N D A) (hp : Principal C N D A) (hq : 0 < q)
    (hu : q ≤ Q) (hb : (Q:ℝ) ≤ sqrt N) (hw : Squarefree q)
    (hh : 0 ≤ H) (h : quiet N Q D A H) :
    |((congruent N q D).card:ℝ) - (congruent N q A).card| ≤ H + tolerance C N + Q := by
  have hq' := Nat.cast_le (α:=ℝ) |>.mpr hu
  have hd := Nat.cast_le (α:=ℝ) |>.mpr (losses_prime hq (D:=D) (fun n hn => (hs.1 n hn).1))
  have ha := hp q hq (hq'.trans hb)
  rw [gap_formula q hs.2.2.1] at ha
  have ht := (abs_nonneg _).trans ha
  have hx := Nat.cast_le (α:=ℝ) |>.mpr (split N q D)
  have hy := Nat.cast_le (α:=ℝ) |>.mpr (split N q A)
  rw [Nat.cast_add] at hx hy
  by_cases hc : N.Coprime q
  · rw [ite_eq_left hc] at hx hy
    have hu₁ := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (in_cell N q D))
    have hu₂ := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card (in_cell N q A))
    have hr := abs_le.mp (h q hq hu hw hc)
    exact abs_le.mpr ⟨by linarith [(abs_le.mp ha).1],by linarith⟩
  rw [ite_eq_right hc,Nat.cast_zero] at hx hy
  exact abs_le.mpr ⟨by linarith [(abs_le.mp ha).1,Nat.cast_nonneg (α:=ℝ) (congruent N q D).card],
    by linarith [Nat.cast_nonneg (α:=ℝ) (congruent N q A).card]⟩

end
end BeaconCells
