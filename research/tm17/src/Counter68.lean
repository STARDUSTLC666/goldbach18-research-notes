import Sweep68
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace TM17.Up

theorem passes (v : Ports) (d a b s t : ℕ) (l r : Bits) (h : a+b+1=d) :
    Run1 (core v) (tick a b s t l r)
      (fork ((a+t)%d) (d-1-(a+t)%d) (s+t) l r) := by
  induction t generalizing a b s with
  | zero =>
    rw [Nat.add_zero, Nat.add_zero, Nat.mod_eq_of_lt (show a < d by omega),
        show d-1-a=b by omega]
    exact Run1.ofGo (by omega) (done v a b s l r)
  | succ t ih =>
    have first : Run1 (core v) (tick a b s (t+1) l r) (back a b s t l r) :=
      Run1.ofGo (by omega) ((outward v a b s l (true::one t (false::r))).plus
        (inward v a b s t l r))
    rw [show s+t.succ=s+1+t by omega]
    apply first.trans_run
    cases b with
    | zero =>
      have step : Run (core v) (back a 0 s t l r) (tick 0 a (s+1) t l r) :=
        Run.ofGo (reset v (a+1) l (one (s+1) (false::one t (false::r))))
      rw [show a+t.succ=t+d by omega, Nat.add_mod_right]
      have g := ih 0 a (s+1) (by omega)
      rw [Nat.zero_add] at g
      exact step.trans g.run
    | succ b =>
      rw [show a+t.succ=a+1+t by omega]
      exact (ih (a+1) b (s+1) (by omega)).run

theorem rounds (v : Ports) (d t : ℕ) (l r : Bits) (hd : 2 ≤ d) :
    Run1 (core v) (tick 0 (d-1) 0 t l r)
      (fork (t%d) (d-1-t%d) t l r) := by
  simpa only [Nat.zero_add] using passes v d 0 (d-1) 0 t l r (by omega)

theorem last_residue {d t : ℕ} (hd : 2 ≤ d) :
    (d-1-t%d=0) ↔ d ∣ (d+t+1) := by
  have h := Nat.mod_lt t (show 0<d by omega)
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_assoc, Nat.add_mod_left,
    ← Nat.mod_add_mod t d 1]
  by_cases e : t%d+1=d
  · rw [e, Nat.mod_self]
    omega
  · rw [Nat.mod_eq_of_lt (show t%d+1<d by omega)]
    omega

end TM17.Up
#print axioms TM17.Up.passes
