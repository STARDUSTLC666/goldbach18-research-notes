import Defs
import Mathlib.Data.Nat.Prime.Basic

/-! A bitset checker for the concrete finite cutoff required by Long17. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace TM17.Bits

private def geom (d : ℕ) : ℕ → ℕ
 | 0 => 0
 | n+1 => 1 + 2^d * geom d n

private theorem geom_eq (d n : ℕ) :
    (2^d-1) * geom d n = 2^(d*n)-1 := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [geom, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm, ih, Nat.mul_sub, Nat.mul_one,
        Nat.mul_succ, Nat.add_comm (d*n) d, pow_add]
    have h : 0 < 2^d := Nat.pow_pos (by decide)
    have h' : 0 < 2^(d*n) := Nat.pow_pos (by decide)
    have he := Nat.mul_le_mul_left (2^d) (show 1 ≤ 2^(d*n) from h')
    rw [Nat.mul_one] at he
    omega

theorem pattern_bit {d n k : ℕ} (hd : 0 < d) (hk : k < n) :
    (pattern d n).testBit (d*k) = true := by
  have hd' : 1 < 2^d := Nat.one_lt_two_pow (by omega)
  rw [pattern, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.one_mul,
      ← geom_eq, Nat.mul_div_cancel_left _ (show 0 < 2^d-1 by omega)]
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero =>
      rw [geom, Nat.mul_zero, Nat.testBit_zero]
      apply decide_eq_true
      obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
      rw [pow_succ, Nat.mul_comm (2^a) 2, Nat.mul_assoc, Nat.add_mul_mod_self_left]
    | succ k =>
      rw [Nat.mul_succ, Nat.add_comm (d*k) d, ← Nat.testBit_shiftRight, geom,
          Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (by omega),
          Nat.div_eq_of_lt hd', Nat.zero_add]
      exact ih (by omega)

theorem stripe_bit {s w d j : ℕ} (hd : 0 < d) (hw : j < w) (h : d ∣ s+j) :
    (stripe s w d).testBit j = true := by
  have hm : d ∣ (s%d+j) := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_add_mod]
    exact Nat.dvd_iff_mod_eq_zero.mp h
  have hl : (s%d+j)/d < w/d+2 := by
    apply (Nat.div_lt_iff_lt_mul hd).mpr
    have a := Nat.mod_lt s hd
    have b := Nat.mod_lt w hd
    have c := Nat.mod_add_div w d
    rw [Nat.mul_comm, Nat.mul_add, Nat.mul_two]
    omega
  rw [stripe, Nat.testBit_shiftRight]
  have ht := pattern_bit hd hl
  rwa [Nat.mul_div_cancel' hm] at ht

theorem joined_bit (f : ℕ → ℕ) (xs : List ℕ) (i : ℕ) :
    (joined f xs).testBit i = true ↔ ∃ a ∈ xs, (f a).testBit i = true := by
  induction xs with
  | nil => simp [joined]
  | cons a xs ih =>
    rw [joined, Nat.testBit_or, Bool.or_eq_true, ih]
    simp

def covers (ds : List ℕ) (lim : ℕ) : Prop :=
  ∀ d : ℕ, d.Prime → d < lim → d ∈ ds

theorem clean_prime {s w j lim : ℕ} {divs : List ℕ}
    (hs : 2 ≤ s) (hw : j < w) (hu : s+j < lim*lim)
    (hds : covers divs lim)
    (hc : (((1 <<< w)-1) ^^^ joined (stripe s w) divs).testBit j = true) :
    (s+j).Prime := by
  rw [Nat.testBit_xor, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one,
      decide_eq_true hw] at hc
  by_contra h
  have a := Nat.minFac_prime (show s+j ≠ 1 by omega)
  have b := Nat.minFac_sq_le_self (show 0 < s+j by omega) h
  rw [sq] at b
  have t : (s+j).minFac < lim := by
    by_contra! ht
    have := Nat.mul_le_mul ht ht
    omega
  have bit := (joined_bit (stripe s w) divs j).mpr
    ⟨_, hds _ a t, stripe_bit a.pos hw (Nat.minFac_dvd _)⟩
  rw [bit] at hc
  contradiction

theorem covered_bit {z pad cnt k : ℕ} {lst : List ℕ}
    (h : ((joined (fun p => z <<< p) lst &&& (pattern 2 cnt <<< pad)) ==
          (pattern 2 cnt <<< pad)) = true)
    (hk : k < cnt) :
    ∃ p ∈ lst, p ≤ pad+2*k ∧ z.testBit (pad+2*k-p) = true := by
  have e := congrArg (fun x : ℕ => x.testBit (pad+2*k)) (eq_of_beq h)
  have goal : (pattern 2 cnt <<< pad).testBit (pad+2*k) = true := by
    rw [Nat.testBit_shiftLeft, Nat.add_sub_cancel_left, pattern_bit (by decide) hk,
       decide_eq_true (show pad+2*k ≥ pad by omega)]
    rfl
  change ((_ &&& (pattern 2 cnt <<< pad)) : ℕ).testBit (pad+2*k) = _ at e
  rw [Nat.testBit_and, goal, Bool.and_true, joined_bit] at e
  obtain ⟨p,hp,hy⟩ := e
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at hy
  exact ⟨p,hp,of_decide_eq_true hy.1,hy.2⟩

def rounded (n : ℕ) : Prop := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p+q

theorem area_ok {s pad cnt k lim : ℕ} {divs lst : List ℕ}
    (hs : 2 ≤ s) (hu : s+pad+2*k < lim*lim)
    (hds : covers divs lim) (hps : ∀ p ∈ lst, p.Prime)
    (h : area s pad cnt divs lst = true) (hk : k < cnt) :
    rounded (s+pad+2*k) := by
  unfold area at h
  obtain ⟨p,hp,hle,hc⟩ := covered_bit h hk
  exact ⟨p, s+(pad+2*k-p), hps p hp, clean_prime hs (by omega) (by omega) hds hc, by omega⟩

