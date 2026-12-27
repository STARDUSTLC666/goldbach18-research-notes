import FastCoreSkeleton

/-!
Space-time constraints on two deterministic computations agreeing on
the same input interval around the scanning head.
-/
set_option autoImplicit false
namespace Goldbach18.Twin33
variable {k : ℕ} {M : Machine k} {x y : Config k} {n : ℕ}

def move (x : Config k) (b : Bool) (d : ℤ) (s : Fin k) : Config k :=
  (s, fun i => if i+d=0 then b else x.2 (i+d))

def read (M : Machine k) (x : Config k) := act M x.1 (x.2 0)

def dir (r : Bool) : ℤ := if r then 1 else -1

theorem dir_bound (r : Bool) : -1 ≤ dir r ∧ dir r ≤ 1 := by
  cases r <;> decide

theorem peel {w : Config k} (h : run M x (n+1) = some w) :
    ∃ b r s, read M x = some (b,r,s) ∧
      run M (move x b (dir r) s) n = some w := by
  rw [Nat.add_comm,run_add] at h
  change (step M x).bind _ = _ at h
  unfold step at h
  change ((read M x).map _).bind _ = _ at h
  cases he : read M x with
  | none => rw [he] at h; contradiction
  | some a =>
    rcases a with ⟨b,r,s⟩
    rw [he] at h
    exact ⟨b,r,s,rfl,h⟩

theorem pair_tail (e : Fin k) (p q : ℕ) :
    (pair e p q).2 ((p : ℤ)+q+2) = true := by
  apply decide_eq_true
  omega

theorem pair_neg (e : Fin k) (p q : ℕ) {i : ℤ} (hi : i < 0) :
    (pair e p q).2 i = false := by
  apply decide_eq_false
  omega

/-- The rightmost marked cell relative to the head can move right
by at most one cell per step, allowing the head to write a new mark. -/
theorem growth (h : run M x n = some y) (a : ℤ) (ha : 0 ≤ a)
    (outside : ∀ i : ℤ, a < i → x.2 i = false) :
    ∀ i : ℤ, a+n < i → y.2 i = false := by
  induction n generalizing x a with
  | zero =>
    change some x = some y at h
    cases h
    simpa using outside
  | succ n ih =>
    obtain ⟨b,r,s,_,g⟩ := peel h
    have bd := dir_bound r
    have out : ∀ i : ℤ, a+1 < i → (move x b (dir r) s).2 i = false := by
      intro i hi
      change (if i+dir r=0 then b else x.2 (i+dir r)) = false
      rw [ite_eq_right (by omega)]
      exact outside _ (by omega)
    intro i hi
    exact ih g (a+1) (by omega) out i (by omega)

/-- A mark to the left cannot disappear until the head has reached it.
The target is an ordinary two-block word measured relative to its own head. -/
theorem retreat {p q : ℕ} {e : Fin k} (h : run M x n = some (pair e p q))
    (a : ℤ) (mark : x.2 (-a) = true) : a ≤ n := by
  induction n generalizing x a with
  | zero =>
    change some x = _ at h
    cases h
    by_contra! u
    rw [pair_neg e p q (by omega : -a < 0)] at mark
    contradiction
  | succ n ih =>
    obtain ⟨b,r,s,_,g⟩ := peel h
    have bd := dir_bound r
    by_cases ha : a ≤ 0
    · omega
    have step : (move x b (dir r) s).2 (-(a+dir r)) = true := by
      unfold move
      simp only [show -(a+dir r)+dir r = -a by omega, ite_eq_right (by omega : -a ≠ 0)]
      exact mark
    have := ih g (a+dir r) step
    omega

/-- The gap at t and the right end at u are still untouched.
Absolute head position is d. -/
structure Suffix (x : Config k) (d t u : ℤ) : Prop where
  gap : x.2 (t-d) = false
  last : x.2 (u-d) = true
  beyond : ∀ i : ℤ, u-d < i → x.2 i = false

namespace Suffix
variable {d t u : ℤ}

theorem shift (h : Suffix x d t u) (a : d < t) (v : t ≤ u)
    (b : Bool) (δ : ℤ) (s : Fin k) :
    Suffix (move x b δ s) (d+δ) t u := by
  constructor
  · unfold move
    simp only [show t-(d+δ)+δ=t-d by omega, ite_eq_right (by omega : t-d ≠ 0)]
    exact h.gap
  · unfold move
    simp only [show u-(d+δ)+δ=u-d by omega, ite_eq_right (by omega : u-d ≠ 0)]
    exact h.last
  · intro i hi
    change (if i+δ=0 then b else x.2 (i+δ)) = false
    rw [ite_eq_right (by omega)]
    exact h.beyond _ (by omega)

theorem impossible {p q : ℕ} {e : Fin k}
    (h : Suffix (pair e p q) d t u) (ht : t=(p:ℤ)+2) (hu : u=(p:ℤ)+q+2) : False := by
  by_cases hp : 0 < d
  · have b := h.beyond ((p:ℤ)+q+2) (by omega)
    rw [pair_tail] at b
    contradiction
  have a := h.last
  change decide _ = true at a
  have f := of_decide_eq_true a
  have g := h.gap
  change decide _ = false at g
  have z := of_decide_eq_false g
  omega

theorem turnaround {p q : ℕ} {e : Fin k}
    (h : Suffix x d t u) (ht : t=(p:ℤ)+2) (hu : u=(p:ℤ)+q+2) (hd : d ≤ t)
    (g : run M x n = some (pair e p q)) : 2*t-d ≤ n := by
  induction n generalizing x d with
  | zero =>
    change some x = _ at g
    cases g
    exact (h.impossible ht hu).elim
  | succ n ih =>
    by_cases b : d=t
    · have u1 := growth g (u-d) (by omega) h.beyond
      by_contra! he
      have f := u1 ((p:ℤ)+q+2) (by omega)
      rw [pair_tail] at f
      contradiction
    obtain ⟨w,r,s,_,f⟩ := peel g
    have bd := dir_bound r
    have a := h.shift (by omega) (by omega) w (dir r) s
    have := ih a (by omega) f
    omega

end Suffix
end Goldbach18.Twin33

#print axioms Goldbach18.Twin33.growth
#print axioms Goldbach18.Twin33.retreat
#print axioms Goldbach18.Twin33.Suffix.turnaround
