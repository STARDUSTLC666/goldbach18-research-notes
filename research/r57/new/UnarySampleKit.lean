/-
Copyright (c) 2026 STARDUSTLC666. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: STARDUSTLC666

Exact consistency of finite, partially labelled unary samples.
The proof uses the classical tail-and-cycle description of a finite orbit.
It generalizes the author's fixed-budget sample analysis in the TM18
research notes (R56). No machine-specific definitions are required.

`realizable_iff` replaces search over transition tables by k period tests.
`small_obstruction` extracts at most k samples of each sign on failure.
-/
import Mathlib

namespace GoldbachCircleToolkit.UnarySample

open Finset

/-- A deterministic system with k available states. Unused states are allowed. -/
def Realizable (k : ℕ) (yes no : Finset ℕ) : Prop :=
  ∃ (start : Fin k) (step : Fin k → Fin k) (label : Fin k → Bool),
    (∀ n ∈ yes, label (step^[n] start) = true) ∧
    (∀ n ∈ no, label (step^[n] start) = false)

/-- A prefix of length k - p followed by a cycle of length p identifies i and j. -/
def clash (k p i j : ℕ) : Prop :=
  i = j ∨ (k - p ≤ i ∧ k - p ≤ j ∧ i % p = j % p)

instance (k p i j : ℕ) : Decidable (clash k p i j) := by
  unfold clash
  infer_instance

/-- Executable filter. A surviving period specifies the transition graph. -/
def periods (k : ℕ) (yes no : Finset ℕ) : Finset ℕ :=
  (Icc 1 k).filter fun p => ∀ i ∈ yes, ∀ j ∈ no, ¬clash k p i j

variable {k p : ℕ} {yes no : Finset ℕ}

/-- Some period works simultaneously for every pair of times on this orbit. -/
theorem orbit_period (start : Fin k) (step : Fin k → Fin k) :
    ∃ p ∈ Icc 1 k, ∀ i j, clash k p i j → step^[i] start = step^[j] start := by
  obtain ⟨u, v, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (k + 1) => step^[i.val] start) (by simp)
  obtain ⟨s, t, hst, htk, same⟩ :
      ∃ s t : ℕ, s < t ∧ t ≤ k ∧ step^[s] start = step^[t] start := by
    rcases lt_or_gt_of_ne ne with h | h
    · exact ⟨u, v, h, Nat.lt_succ_iff.mp v.isLt, eq⟩
    · exact ⟨v, u, h, Nat.lt_succ_iff.mp u.isLt, eq.symm⟩
  refine ⟨t - s, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  have jump (n : ℕ) (hn : s ≤ n) : step^[n] start = step^[n + (t - s)] start := by
    have h := congrArg (step^[n - s]) same
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
      show n - s + s = n by omega, show n - s + t = n + (t - s) by omega] at h
    exact h
  have ordered (i j : ℕ) (hi : k - (t - s) ≤ i) (le : i ≤ j)
      (e : i ≡ j [MOD t - s]) : step^[i] start = step^[j] start := by
    obtain ⟨m, hm⟩ := (Nat.modEq_iff_dvd' le).mp e
    rw [show j = i + (t - s) * m by omega]
    clear hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact ih.trans (jump _ (by omega))
  rintro i j (rfl | ⟨hi, hj, e⟩)
  · rfl
  rcases le_total i j with h | h
  · exact ordered i j hi h e
  · exact (ordered j i hj h e.symm).symm

/-- Increment along the chain, then return from the last state to k - p. -/
def advance (hp : 1 ≤ p) (x : Fin k) : Fin k :=
  if h : x.val + 1 < k then ⟨x.val + 1, h⟩ else ⟨k - p, by omega⟩

/-- State reached after n input letters in the canonical realization. -/
def position (hp : 1 ≤ p) (hk : p ≤ k) (n : ℕ) : Fin k :=
  (advance hp)^[n] ⟨0, by omega⟩

theorem position_bounds (hp : 1 ≤ p) (hk : p ≤ k) (n : ℕ) :
    min n (k - p) ≤ (position hp hk n).val ∧ (position hp hk n).val ≤ n ∧
    n ≡ (position hp hk n).val [MOD p] := by
  induction n with
  | zero => exact ⟨min_le_left _ _, le_rfl, Nat.ModEq.refl _⟩
  | succ n ih =>
    have e : position hp hk (n + 1) = advance hp (position hp hk n) :=
      Function.iterate_succ_apply' _ _ _
    rw [e]
    obtain ⟨lo, hi, he⟩ := ih
    have h := he.add_right 1
    unfold advance
    split
    · exact ⟨by dsimp; omega, by dsimp; omega, h⟩
    · have last : (position hp hk n).val + 1 = k := by omega
      rw [last] at h
      have back : k - p ≡ k [MOD p] := by
        rw [Nat.modEq_iff_dvd' (by omega), show k - (k - p) = p by omega]
      exact ⟨min_le_right _ _, by dsimp; omega, h.trans back.symm⟩

/-- The maximal admissible prefix introduces no extra identifications. -/
theorem position_eq_iff (hp : 1 ≤ p) (hk : p ≤ k) (i j : ℕ) :
    position hp hk i = position hp hk j ↔ clash k p i j := by
  obtain ⟨li, ui, ei⟩ := position_bounds hp hk i
  obtain ⟨lj, uj, ej⟩ := position_bounds hp hk j
  constructor
  · intro h
    rw [h] at ei
    by_cases he : i = j
    · exact Or.inl he
    have := congrArg Fin.val h
    exact Or.inr ⟨by omega, by omega, ei.trans ej.symm⟩
  rintro (rfl | ⟨hi, hj, e⟩)
  · rfl
  have eq := ei.symm.trans ((show i ≡ j [MOD p] from e).trans ej)
  have aux {x y : Fin k} (hx : k - p ≤ x.val) (h : x.val < y.val)
      (he : x.val ≡ y.val [MOD p]) : False := by
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) ((Nat.modEq_iff_dvd' h.le).mp he)
    omega
  apply Fin.ext
  rcases lt_trichotomy (position hp hk i).val (position hp hk j).val with h | h | h
  · exact (aux (by omega) h eq).elim
  · exact h
  · exact (aux (by omega) h eq.symm).elim

/-- Choose exactly the states visited by positive examples. -/
def output (hp : 1 ≤ p) (hk : p ≤ k) (yes : Finset ℕ) (x : Fin k) : Bool :=
  decide (∃ n ∈ yes, position hp hk n = x)

/-- Exact test, including a zero budget, empty samples and contradictory labels. -/
theorem realizable_iff : Realizable k yes no ↔ (periods k yes no).Nonempty := by
  constructor
  · rintro ⟨start, step, label, pos, neg⟩
    obtain ⟨p, hp, h⟩ := orbit_period start step
    refine ⟨p, mem_filter.mpr ⟨hp, ?_⟩⟩
    intro i hi j hj e
    have eq := pos i hi
    rw [h i j e, neg j hj] at eq
    contradiction
  rintro ⟨p, h⟩
  obtain ⟨hp, ok⟩ := mem_filter.mp h
  obtain ⟨lo, hi⟩ := mem_Icc.mp hp
  refine ⟨⟨0, by omega⟩, advance lo, output lo hi yes, ?_, ?_⟩
  · intro i h
    exact decide_eq_true ⟨i, h, rfl⟩
  intro j hj
  apply decide_eq_false
  rintro ⟨i, h, e⟩
  exact ok i h j hj ((position_eq_iff lo hi i j).mp e)

/-- A failed budget has a short certificate, independent of the original
sample sizes. Pick one conflicting pair for each possible period. -/
theorem small_obstruction (h : ¬ Realizable k yes no) :
    ∃ y ⊆ yes, ∃ z ⊆ no, y.card ≤ k ∧ z.card ≤ k ∧ ¬ Realizable k y z := by
  have bad (p : ℕ) (hp : p ∈ Icc 1 k) :
      ∃ i j, i ∈ yes ∧ j ∈ no ∧ clash k p i j := by
    by_contra! h'
    apply h
    apply realizable_iff.mpr
    exact ⟨p, mem_filter.mpr ⟨hp, fun i hi j hj => h' i j hi hj⟩⟩
  choose! i j hij using bad
  have size (f : ℕ → ℕ) : ((Icc 1 k).image f).card ≤ k := by
    exact card_image_le.trans (by simp)
  refine ⟨(Icc 1 k).image i, ?_, (Icc 1 k).image j, ?_, size i, size j, ?_⟩
  · rintro _ hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    exact (hij p hp).1
  · rintro _ hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    exact (hij p hp).2.1
  intro r
  obtain ⟨p, hp⟩ := realizable_iff.mp r
  obtain ⟨mem, ok⟩ := mem_filter.mp hp
  exact ok _ (mem_image_of_mem i mem) _ (mem_image_of_mem j mem) (hij p mem).2.2

end GoldbachCircleToolkit.UnarySample
