import WeightedDyad
import WeightedLoss
/-! A reciprocal lower bound forces both a long span and many active
primes beyond any short initial segment. -/
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace Gold32
open Finset Frontier
variable {E : Finset ℕ} {j L C d u n : ℕ}

theorem mass_reaches (hd : 2^j≤d) (hj : 0<j) (cp : 0<C)
    (h : ∀ p∈E, d<p ∧ p≤u ∧ p.Prime) (budget : 1≤(C:ℚ)*mass E) :
    d*2^(j/(2*C)) < u := by
  let L := j/(2*C)
  by_contra! no
  have b := span_mass (L:=L) (E:=E) hd (fun p hp =>
    ⟨(h p hp).1,(h p hp).2.1.trans no,(h p hp).2.2⟩)
  have c : 0<(C:ℚ) := by exact_mod_cast cp
  have t : (j:ℚ)≤(C:ℚ)*(mass E*j) := by
    rw [←mul_assoc]
    exact le_mul_of_one_le_left (by positivity) budget
  have pos : 0<L := by
    by_contra! z
    have v := t.trans (mul_le_mul_of_nonneg_left b.1 c.le)
    rw [Nat.eq_zero_of_le_zero z,Nat.cast_zero,mul_zero,mul_zero] at v
    exact (not_lt_of_ge v) (by exact_mod_cast hj)
  have e : 2*(C:ℚ)*L ≤ j := by exact_mod_cast Nat.mul_div_le j (2*C)
  have g := t.trans_lt (mul_lt_mul_of_pos_left (b.2 pos) c)
  linarith only [e,g]

theorem mass_beyond (hd : 2^j≤d) (h : ∀ p∈E, d<p ∧ p.Prime)
    (budget : 1≤(C:ℚ)*mass E) :
    (j-2*C*L)*(d*2^L) ≤ C*j*(E.filter fun p => d*2^L<p).card := by
  let B := d*2^L
  let T := E.filter fun p => ¬p≤B
  have a := (span_mass (L:=L) (E:=E.filter fun p => p≤B) hd (by
    intro p hp
    obtain ⟨x,y⟩ := mem_filter.mp hp
    exact ⟨(h p x).1,y,(h p x).2⟩)).1
  have b : mass T * B ≤ T.card := low_mass fun _ hp => (lt_of_not_ge (mem_filter.mp hp).2).le
  rw [←split_mass E B] at budget
  change 1 ≤ (C:ℚ)*(mass (E.filter fun p => p≤B)+mass T) at budget
  have bound : (j:ℚ)*B ≤ 2*(C:ℚ)*L*B + (C:ℚ)*j*T.card := by
    linarith only [mul_le_mul_of_nonneg_right budget (by positivity : (0:ℚ)≤(j:ℚ)*B),
      mul_le_mul_of_nonneg_right a (by positivity : (0:ℚ)≤(C:ℚ)*B),
      mul_le_mul_of_nonneg_right b (by positivity : (0:ℚ)≤(C:ℚ)*j)]
  have z : j*B ≤ 2*C*L*B + C*j*T.card := by exact_mod_cast bound
  have v : (j-2*C*L)*B ≤ C*j*T.card := by
    rw [Nat.sub_mul,Nat.sub_le_iff_le_add]
    rwa [add_comm]
  simpa only [T,B,not_le] using v

lemma power_gain {a : ℕ} (hd : 0<d) (ha : 0<a) (h : d*2^(d.log2/a)<u) :
    d^(a+1)<(2*u)^a := by
  let L := d.log2/a
  have v : d.log2+1 ≤ (L+1)*a := by
    rw [Nat.mul_comm]
    exact Nat.lt_mul_div_succ d.log2 ha
  have t : d < (2^(L+1))^a := by
    rw [←pow_mul]
    exact Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) v)
  have b : d*2^(L+1) ≤ 2*u := by
    rw [pow_succ,←mul_assoc,mul_comm _ 2]
    exact Nat.mul_le_mul_left _ h.le
  rw [pow_succ]
  exact (Nat.mul_lt_mul_of_pos_left t (pow_pos hd a)).trans_le
    (by rw [←mul_pow];exact Nat.pow_le_pow_left b a)

theorem active_gain (hd : 2≤d) (cp : 0<C)
    (budget : 1≤(C:ℚ)*mass (active n d u)) :
    d*2^(d.log2/(2*C))<u ∧ d^(2*C+1)<(2*u)^(2*C) ∧
      ∀ L : ℕ,
        (d.log2-2*C*L)*(d*2^L) ≤ C*d.log2*((active n d u).filter fun p => d*2^L<p).card := by
  have e := Nat.log2_self_le (by omega : d≠0)
  have j : 1≤d.log2 := (Nat.le_log2 (by omega)).mpr hd
  have f (p : ℕ) (hp : p∈active n d u) := active_deep p hp
  have g := mass_reaches e j cp (fun p hp =>
    ⟨(f p hp).1,(active_mem.mp hp).2.1,(f p hp).2.1⟩) budget
  exact ⟨g,power_gain (by omega) (by omega) g,fun _ =>
    mass_beyond e (fun p hp => ⟨(f p hp).1,(f p hp).2.1⟩) budget⟩

end Gold32
#print axioms Gold32.mass_reaches
#print axioms Gold32.mass_beyond
#print axioms Gold32.power_gain
#print axioms Gold32.active_gain
