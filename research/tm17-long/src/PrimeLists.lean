import Defs
import Mathlib.Data.Nat.Prime.Basic
/-! Certify the lists used by the bounded check on the blank machine.
   The cover only tests the gaps in the list. -/
set_option autoImplicit false
set_option maxRecDepth 45000
set_option maxHeartbeats 5000000
namespace TM17.Bits

def hasDivisor (n : ℕ) : Bool :=
  mini.any fun d => decide (2≤d ∧ d<n ∧ n%d=0)

theorem hasDivisor_ok {n : ℕ} (h : hasDivisor n = true) : ¬n.Prime := by
  intro hp
  obtain ⟨d,_,g⟩ := List.any_eq_true.mp h
  obtain ⟨lo,hi,eq⟩ := of_decide_eq_true g
  exact (Nat.prime_def_lt'.mp hp).2 d lo hi (Nat.dvd_of_mod_eq_zero eq)

def gap (l u : ℕ) : Bool :=
  (List.range (u-l)).all fun j => hasDivisor (l+j)

theorem gap_ok {l u x : ℕ} (h : gap l u = true) (lo : l≤x) (hi : x<u) : ¬x.Prime := by
  have a := List.all_eq_true.mp h (x-l) (List.mem_range.mpr (by omega))
  apply hasDivisor_ok
  simpa only [Nat.add_sub_of_le lo] using a

def cover (u : ℕ) : List ℕ → ℕ → Bool
  | [], l => gap l u
  | d::ds, l => gap l d && cover u ds (d+1)

theorem cover_ok {l u x : ℕ} {v : List ℕ} (h : cover u v l = true)
    (lo : l≤x) (hi : x<u) (p : x.Prime) : x∈v := by
  induction v generalizing l with
  | nil => exact (gap_ok h lo hi p).elim
  | cons d ds ih =>
    rw [cover,Bool.and_eq_true] at h
    rcases lt_trichotomy x d with a|a|a
    · exact (gap_ok h.1 lo a p).elim
    · exact List.mem_cons.mpr (.inl a)
    exact List.mem_cons.mpr (.inr (ih h.2 a))

theorem cover_ds : cover 6110 ds 2 = true := by decide +kernel
theorem cover_mini : cover 100 mini 2 = true := by decide +kernel

theorem ds_covers : ∀ d : ℕ, d.Prime → d<6110 → d∈ds :=
  fun _ hp hi => cover_ok cover_ds hp.two_le hi hp
theorem mini_covers : ∀ d : ℕ, d.Prime → d<100 → d∈mini :=
  fun _ hp hi => cover_ok cover_mini hp.two_le hi hp

def tested (p : ℕ) : Bool := if p<100 then decide p.Prime
  else decide (p<100*100) && mini.all fun d => (p%d != 0)

theorem tested_ok {p : ℕ} (h : tested p = true) : p.Prime := by
  unfold tested at h
  split at h
  · exact of_decide_eq_true h
  rw [Bool.and_eq_true] at h
  by_contra bad
  have small := Nat.minFac_sq_le_self (by omega : 0<p) bad
  have u := Nat.minFac_prime (by omega : p≠1)
  have le : p.minFac<100 := by
    have := of_decide_eq_true h.1
    by_contra! nope
    have := Nat.mul_le_mul nope nope
    rw [sq] at small
    omega
  have k := List.all_eq_true.mp h.2 p.minFac (mini_covers _ u le)
  exact (bne_iff_ne.mp k) (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))

theorem listOK {ps : List ℕ} (h : ps.all tested = true) :
    ∀ p ∈ ps, p.Prime := fun p u => tested_ok (List.all_eq_true.mp h p u)

theorem ps_ok : ∀ p ∈ ps, p.Prime := listOK (by decide +kernel)
theorem mid_ok : ∀ p ∈ mid, p.Prime := listOK (by decide +kernel)
theorem tiny_ok : ∀ p ∈ tiny, p.Prime := listOK (by decide +kernel)
end TM17.Bits
#print axioms TM17.Bits.ds_covers
#print axioms TM17.Bits.ps_ok
#print axioms TM17.Bits.mini_covers
#print axioms TM17.Bits.mid_ok
#print axioms TM17.Bits.tiny_ok
