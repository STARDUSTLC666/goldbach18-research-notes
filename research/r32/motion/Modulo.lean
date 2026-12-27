import Base

/-!
Arithmetic of descending trial division. All tape motion is confined to the
four hypotheses InitLaw, StartLaw, IterLaw and EndLaw. No hypothesis about
prime sums or about the actual blank-tape trajectory is used.
-/
set_option autoImplicit false
namespace New18

/-- For `u` remaining iterations, the first counter ends at `(a+u) % d`.
The fixed quantity `a+b+1` is the current trial divisor. -/
theorem remainder_loop (it : IterLaw) (l r : Tape) (d u s a b : ℕ)
    (hs : 1 ≤ s) (hd : a+b+1 = d) :
    Go (inner l r u s a b)
       (inner l r 0 (u+s) ((a+u)%d) (d-1-(a+u)%d)) := by
  induction u generalizing s a b with
  | zero =>
    rw [Nat.zero_add,Nat.add_zero,Nat.mod_eq_of_lt (by omega : a < d),
      show d-1-a = b by omega]
    exact stay _
  | succ u ih =>
    have step' := it l r u s a b hs
    rw [show u+1+s = u+(s+1) by omega]
    by_cases hb : b = 0
    · rw [ite_eq_left hb] at step'
      rw [show a+(u+1) = u+d by omega,Nat.add_mod_right]
      have rest := ih (s+1) 0 a (by omega) (by omega)
      rw [Nat.zero_add] at rest
      exact chain step' rest
    · rw [ite_eq_right hb] at step'
      rw [show a+(u+1) = a+1+u by omega]
      exact chain step' (ih (s+1) (a+1) (b-1) (by omega) (by omega))

/-- At the end of a trial `t+d+1=n`, the second counter vanishes exactly
for divisors of n. This includes d=1 and the initial trial t=0. -/
theorem counter_zero {n t d : ℕ} (hd : 0 < d) (ht : t+d+1 = n) :
    d-1-t%d = 0 ↔ d ∣ n := by
  have rem : n%d = (t%d+1)%d := by
    rw [← ht,show t+d+1=t+1+d by omega,Nat.add_mod_right,Nat.mod_add_mod]
  have lt := Nat.mod_lt t hd
  rw [Nat.dvd_iff_mod_eq_zero,rem]
  by_cases h : t%d+1=d
  · rw [h,Nat.mod_self]
    omega
  · rw [Nat.mod_eq_of_lt (by omega : t%d+1 < d)]
    omega

theorem trial_division (start : StartLaw) (it : IterLaw) (fin : EndLaw)
    (l r : Tape) (n t d : ℕ) (hd : 0 < d) (ht : t+d+1 = n) :
    Go (trial l r t d)
       (if d ∣ n then finish l r (t+3) (d-1) else trial l r (t+1) (d-1)) := by
  have h := start l r t (d-1)
  rw [Nat.sub_add_cancel hd] at h
  have g := remainder_loop it l r d t 1 0 (d-1) (by decide) (by omega)
  rw [Nat.zero_add] at g
  have c := fin l r t (t%d) (d-1-t%d)
  have lt := Nat.mod_lt t hd
  by_cases v : d ∣ n
  · have hz := (counter_zero hd ht).mpr v
    rw [ite_eq_left hz,show t%d=d-1 by omega] at c
    rw [ite_eq_left v]
    have e := chain h g
    rw [show t%d=d-1 by omega] at e
    exact chain e c
  · have hn := mt (counter_zero hd ht).mp v
    rw [ite_eq_right hn,show t%d+(d-1-t%d) = d-1 by omega] at c
    rw [ite_eq_right v]
    exact chain (chain h g) c

private theorem descend (start : StartLaw) (it : IterLaw) (fin : EndLaw)
    (l r : Tape) (n t d : ℕ) (hd : 0 < d) (ht : t+d+1 = n)
    (past : ∀ k, d < k → k < n → ¬k ∣ n)
    (here : Pos (entry l r n) (trial l r t d)) :
    ∃ e u : ℕ, 0 < e ∧ e < n ∧ e ∣ n ∧ u+e+1=n ∧
      (∀ k, e < k → k < n → ¬k ∣ n) ∧
      Pos (entry l r n) (finish l r (u+3) (e-1)) := by
  induction d generalizing t with
  | zero => omega
  | succ d ih =>
    have next := onward here (trial_division start it fin l r n t (d+1) hd ht)
    by_cases v : d+1 ∣ n
    · rw [ite_eq_left v] at next
      exact ⟨d+1,t,hd,by omega,v,ht,past,next⟩
    · rw [ite_eq_right v,Nat.add_sub_cancel] at next
      have pos : 0 < d := by
        by_contra h
        rw [show d=0 by omega] at v
        exact v (one_dvd n)
      refine ih (t+1) pos (by omega) ?_ next
      intro k hk hkn
      by_cases e : k = d+1
      · exact e.symm ▸ v
      · exact past k (by omega) hkn

/-- Sharper than the prime/composite dichotomy: the detected divisor is the
greatest proper positive divisor of n. The visit takes positive time. -/
theorem trial_factor (init : InitLaw) (start : StartLaw) (it : IterLaw) (fin : EndLaw)
    (l r : Tape) (n : ℕ) (hn : 2 ≤ n) :
    ∃ d t : ℕ, 0 < d ∧ d < n ∧ d ∣ n ∧ t+d+1=n ∧
      (∀ k, d < k → k < n → ¬k ∣ n) ∧
      Pos (entry l r n) (finish l r (t+3) (d-1)) :=
  descend start it fin l r n 0 (n-1) (by omega) (by omega)
    (by intro k h g; omega) (init l r n hn)

theorem block (init : InitLaw) (start : StartLaw) (it : IterLaw) (fin : EndLaw) : BlockLaw := by
  intro l r n hn
  obtain ⟨d,t,hd,lt,div,ht,past,visit⟩ := trial_factor init start it fin l r n hn
  constructor
  · intro pr
    have e := (pr.eq_one_or_self_of_dvd d div).resolve_right (by omega)
    rw [show t+3=n+1 by omega,show d-1=0 by omega] at visit
    exact visit
  · intro np
    have h : 2 ≤ d := by
      by_contra small
      exact np (Nat.prime_def_lt'.mpr ⟨hn,fun k hk hkn => past k (by omega) hkn⟩)
    refine ⟨t+3,d-2,by omega,?_⟩
    rw [show d-2+1=d-1 by omega]
    exact visit

#print axioms remainder_loop
#print axioms counter_zero
#print axioms trial_division
#print axioms trial_factor
#print axioms block
end New18
