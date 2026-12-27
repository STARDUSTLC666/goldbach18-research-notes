import Bits
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace OddCert

variable {s b p i k n : ℕ}
private def bars (p : ℕ) : ℕ → ℕ
 | 0 => 0
 | t+1 => bars p t * 2^p + 1

private theorem bars_id (p n : ℕ) :
    bars p n * (2^p-1) + 1 = 2^(n*p) := by
  induction n with
  | zero => simp [bars]
  | succ n ih =>
    rw [bars, Nat.succ_mul n p, pow_add, ← ih]
    calc
      _ = bars p n * (2^p-1) * 2^p + (2^p-1 + 1) := by ring
      _ = _ := by rw [Nat.sub_add_cancel (Nat.two_pow_pos p)]; ring

private theorem geom_eq (hp : 0 < p) (b : ℕ) : geom p b = bars p (b/p+1) := by
  have h := bars_id p (b/p+1)
  simp only [geom, ones, Nat.shiftLeft_eq, one_mul, ← h, Nat.add_sub_cancel]
  exact Nat.mul_div_cancel _ (Nat.sub_pos_of_lt (Nat.one_lt_two_pow hp.ne'))

private theorem bit_bars (hp : 0 < p) (hk : k < n) :
    (bars p n).testBit (k*p) = true := by
  have e := Nat.one_lt_two_pow hp.ne'
  obtain _ | t := n
  · omega
  induction k generalizing t with
  | zero =>
    rw [Nat.zero_mul, bars, Nat.testBit_zero]
    have d : 2 ∣ 2^p := dvd_pow_self _ hp.ne'
    have g := Nat.mod_eq_zero_of_dvd (d.trans (dvd_mul_left (2^p) (bars p t)))
    simp [Nat.add_mod, g]
  | succ k ih =>
    cases t with
    | zero => omega
    | succ t =>
      rw [Nat.succ_mul k p, Nat.testBit_add, bars, Nat.mul_comm (bars _ _) _,
        Nat.mul_add_div (Nat.two_pow_pos p), Nat.div_eq_of_lt e, Nat.add_zero]
      exact ih t (by omega)

private theorem bit_geom (hp : 0 < p) (hk : k*p < b) :
    (geom p b).testBit (k*p) = true := by
  rw [geom_eq hp]
  apply bit_bars hp
  exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hp).mpr hk.le)

private theorem align (hp : p.Prime) (po : p % 2 = 1) (hd : p ∣ 2*(s+i)+1) :
    (s+i) % p = p/2 := by
  have pp := hp.two_le
  have e : 2*(s+i)+1 ≡ 2*(p/2)+1 [MOD p] := by
    rw [show 2*(p/2)+1=p by omega]
    exact (Nat.mod_eq_zero_of_dvd hd).trans (Nat.mod_self p).symm
  have u := Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) e
  have c : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr
    (fun h => by have := Nat.le_of_dvd (by decide : 0<2) h; omega)
  have v : (s+i) % p = p/2 % p := Nat.ModEq.cancel_left_of_coprime c u
  rwa [Nat.mod_eq_of_lt (show p/2 < p by omega)] at v

private theorem hit_index (hp : p.Prime) (po : p % 2 = 1) (hd : p ∣ 2*(s+i)+1)
    (ht : p < 2*(s+i)+1) : ∃ j, i = start s p + j*p := by
  have h := align hp po hd
  have id := Nat.mod_add_div i p
  rw [Nat.mul_comm] at id
  unfold start
  split
  · rename_i hz
    subst s
    rw [zero_add] at h ht
    rw [h] at id
    cases hx : i/p with
    | zero => rw [hx, zero_mul] at id; omega
    | succ j => rw [hx, Nat.succ_mul] at id; exact ⟨j, by omega⟩
  · have hmod : s%p + i ≡ s%p + (p/2 + p - s%p) [MOD p] := by
      have hm := Nat.mod_lt s hp.pos
      change (s%p + i)%p = (s%p + (p/2 + p - s%p))%p
      rw [Nat.add_sub_of_le (show s%p ≤ p/2+p by omega), Nat.mod_add_mod, h,
        Nat.add_mod_right, Nat.mod_eq_of_lt (show p/2 < p by omega)]
    have e : i%p = (p/2+p-s%p)%p := Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) hmod
    exact ⟨i/p, by omega⟩

private theorem hit_mark {ps : List ℕ} (mem : p ∈ ps) (hp : p.Prime)
    (po : p % 2 = 1) (hi : i < b) (hd : p ∣ 2*(s+i)+1) (ht : p < 2*(s+i)+1) :
    (marks s b ps).testBit i = true := by
  induction ps with
  | nil => simp at mem
  | cons a ps ih =>
    rw [marks, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp mem with rfl|mem
    · left
      obtain ⟨j, hj⟩ := hit_index hp po hd ht
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, by rw [hj, Nat.add_sub_cancel_left]; exact bit_geom hp.pos (by omega)⟩
    · exact Or.inr (ih mem)

theorem bit_ones (b i : ℕ) : (ones b).testBit i = decide (i < b) := by
  simp [ones, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one]

def Rough (d a : ℕ) : Prop := 2 ≤ a ∧ ∀ p : ℕ, p.Prime → p ≤ d → p < a → ¬p ∣ a
def Has (d : ℕ) (ps : List ℕ) : Prop := ∀ p : ℕ, p.Prime → p ≤ d → 3 ≤ p → p ∈ ps

private theorem bit_rough {d : ℕ} {ps : List ℕ} (all : Has d ps)
    (good : (odds s b ps).testBit i = true) : Rough d (2*(s+i)+1) := by
  rw [odds, Nat.testBit_xor, Nat.testBit_and, bit_ones] at good
  have hi : i < b := by by_contra hn; simp [hn] at good
  have m : (marks s b ps).testBit i = false := by
    cases h : (marks s b ps).testBit i <;> simp [h, hi] at good ⊢
  constructor
  · by_contra hn
    have z : s = 0 := by omega
    have q : i = 0 := by omega
    subst s i
    clear good all
    induction ps with
    | nil => simp [marks] at m
    | cons x xs ih =>
      rw [marks, Nat.testBit_or, Bool.or_eq_false_iff] at m
      exact ih m.2
  · intro p hp bound lt dvd
    have hne : p ≠ 2 := by
      rintro rfl
      have := Nat.mod_eq_zero_of_dvd dvd
      omega
    have pp := hp.two_le
    have hit := hit_mark (all p hp bound (by omega)) hp (hp.eq_two_or_odd.resolve_left hne) hi dvd lt
    simp [hit] at m

private theorem reach_spread {ts : List ℕ} {x : ℕ} (hit : (spread x ts).testBit i = true) :
    ∃ p ∈ ts, p/2+1 ≤ i ∧ x.testBit (i-(p/2+1)) = true := by
  induction ts with
  | nil => simp [spread] at hit
  | cons a ts ih =>
    rw [spread, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at hit
    rcases hit with h|h
    · exact ⟨a, by simp, h⟩
    · obtain ⟨p,m,q⟩ := ih h
      exact ⟨p,List.mem_cons_of_mem a m,q⟩

def Small (ts : List ℕ) := ∀ p ∈ ts, p.Prime ∧ p ≤ 1163 ∧ p%2=1

def Pair (d m : ℕ) : Prop := ∃ p q : ℕ, p.Prime ∧ p ≤ 1163 ∧ Rough d q ∧ m = p+q

theorem sound {d lo : ℕ} {ps ts : List ℕ} (all : Has d ps) (small : Small ts)
    (c : checked ps ts s b lo = true) (l : s+lo ≤ k) (u : k < s+b) : Pair d (2*k) := by
  have hit := congrArg (fun x : ℕ => x.testBit (k-s)) (beq_iff_eq.mp c)
  have hu : k-s < b := by omega
  have hl : ¬ k-s < lo := by omega
  simp only [Nat.testBit_and, Nat.testBit_or, bit_ones, decide_eq_true hu, decide_eq_false hl,
    Bool.or_false, Bool.and_true] at hit
  obtain ⟨p,mem,lp,z⟩ := reach_spread hit
  obtain ⟨pr,le,odd⟩ := small p mem
  exact ⟨p,_,pr,le,bit_rough all z,by omega⟩

theorem prime_of_rough {d a : ℕ} (r : Rough d a) (bound : a < (d+1)^2) : a.Prime := by
  have ha := r.1
  by_contra np
  have b := Nat.minFac_sq_le_self (by omega : 0 < a) np
  have t : a.minFac ≤ d := by
    by_contra h
    have hh := Nat.mul_self_le_mul_self (show d+1 ≤ a.minFac by omega)
    simp only [sq] at b bound
    omega
  exact r.2 _ (Nat.minFac_prime (by omega)) t ((Nat.not_prime_iff_minFac_lt ha).mp np)
    (Nat.minFac_dvd a)

end OddCert
#print axioms OddCert.sound
#print axioms OddCert.prime_of_rough
