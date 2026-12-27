import SparseUnion
import Mathlib.NumberTheory.Primorial
/-! Dyadic intervals starting at an arbitrary integer, with strict control
of the reciprocal sum. The threshold need not be a power of two. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Gold32
open Finset
variable {E : Finset ℕ} {j i L N d : ℕ}

theorem short_interval (low : 2^j ≤ N) (h : ∀ p ∈ E, N < p ∧ p≤N+N ∧ p.Prime) :
    E.card*j ≤ 2*N := by
  have a : (∏ p∈E,p) ∣ Nat.choose (N+N) N := by
    apply prod_primes_dvd _ (fun p hp => (h p hp).2.2.prime)
    intro p hp
    obtain ⟨l,u,v⟩ := h p hp
    exact v.dvd_choose_add l l u
  apply (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp
  calc
    _ = ∏ _p∈E, 2^j := by rw [prod_const,mul_comm E.card,pow_mul]
    _ ≤ ∏ p∈E,p := prod_le_prod (fun p hp => low.trans (h p hp).1.le)
    _ ≤ Nat.choose (N+N) N := Nat.le_of_dvd (Nat.choose_pos (Nat.le_add_right _ _)) a
    _ ≤ 2^(N+N) := Nat.choose_le_two_pow _ _
    _ = _ := by rw [two_mul]

theorem short_band (h : ∀ p ∈ E, 2^i < p ∧ p≤2^(i+1) ∧ p.Prime) :
    E.card*i ≤ 2*2^i := by
  apply short_interval le_rfl
  intro p hp
  obtain ⟨l,u,v⟩ := h p hp
  rw [pow_succ,mul_two] at u
  exact ⟨l,u,v⟩

theorem interval_mass (low : 2^j ≤ N) (h : ∀ p ∈ E, N < p ∧ p≤N+N ∧ p.Prime) :
    mass E * j < 2 := by
  have a := low_mass (E:=E) (v:=N+1) fun p hp => (h p hp).1
  have u : (E.card:ℚ)*j≤2*(N:ℚ) := by exact_mod_cast short_interval low h
  rw [Nat.cast_add,Nat.cast_one] at a
  apply lt_of_mul_lt_mul_right _ (by positivity : (0:ℚ)≤N+1)
  rw [mul_right_comm]
  exact ((mul_le_mul_of_nonneg_right a (by positivity)).trans u).trans_lt (by linarith)

theorem band_mass (le : j ≤ i) (h : ∀ p ∈ E, 2^i < p ∧ p≤2^(i+1) ∧ p.Prime) :
    mass E * j ≤ 2 := by
  apply le_of_lt (interval_mass (Nat.pow_le_pow_right (by decide) le) ?_)
  intro p hp
  obtain ⟨l,u,v⟩ := h p hp
  rw [pow_succ,mul_two] at u
  exact ⟨l,u,v⟩

lemma split_mass (E : Finset ℕ) (B : ℕ) :
    mass (E.filter fun p => p≤B) + mass (E.filter fun p => ¬p≤B) = mass E := by
  unfold mass
  exact sum_filter_add_sum_filter_not _ _ _

theorem span_mass (hd : 2^j ≤ d)
    (h : ∀ p ∈ E, d<p ∧ p≤d*2^L ∧ p.Prime) :
    mass E * j ≤ 2*(L:ℚ) ∧ (0<L → mass E * j < 2*(L:ℚ)) := by
  induction L generalizing E with
  | zero =>
    have empty : E=∅ := by
      apply eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨l,u,_⟩ := h p hp
      rw [pow_zero,mul_one] at u
      omega
    simp [empty,mass]
  | succ L ih =>
    let b := d*2^L
    have a := (ih (E:=E.filter fun p => p≤b) (by
      intro p hp
      obtain ⟨x,y⟩ := mem_filter.mp hp
      exact ⟨(h p x).1,y,(h p x).2.2⟩)).1
    have t := interval_mass (N:=b) (E:=E.filter fun p => ¬p≤b)
      (hd.trans (Nat.le_mul_of_pos_right d (by positivity))) (by
        intro p hp
        obtain ⟨x,y⟩ := mem_filter.mp hp
        obtain ⟨_,u,pr⟩ := h p x
        rw [pow_succ,←mul_assoc,mul_two] at u
        exact ⟨by omega,u,pr⟩)
    rw [←split_mass E b,Nat.cast_succ]
    have g := add_lt_add_of_le_of_lt a t
    rw [←add_mul,show 2*(L:ℚ)+2=2*(L+1:ℚ) by ring] at g
    exact ⟨g.le,fun _ => g⟩
end Gold32
#print axioms Gold32.short_interval
#print axioms Gold32.short_band
#print axioms Gold32.interval_mass
#print axioms Gold32.span_mass
