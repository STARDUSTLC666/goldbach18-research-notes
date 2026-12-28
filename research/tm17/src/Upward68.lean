import Gates68
/-! Both versions of WONDER662's Core12_Upward use the same divider.
Version two replaces a direct write at E0 with a detour via J1 and C0. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace TM17.Up

variable (v : Bool)

theorem fillCell (l r : Bits) :
    Run1 (core (upward v)) (R 4 (true::l) (false::r)) (R 4 (true::true::l) r) := by
  cases v with
  | false => exact ⟨1,by decide,rfl⟩
  | true => exact ⟨3,by decide,rfl⟩

theorem fillBlock (a b : ℕ) (l r : Bits) :
    Run (core (upward v))
      (R 4 (one (a+1) (false::l)) (zero b r)) (R 4 (one (a+b+1) (false::l)) r) := by
  induction b generalizing a with
  | zero => exact Run.refl _
  | succ b ih =>
    have tail := ih (a+1)
    rw [show a+1+b+1=a+(b+1)+1 by omega] at tail
    exact (fillCell v (one a (false::l)) (zero b r)).run.trans tail

theorem upwardIn (a b t : ℕ) (l r : Bits) :
    Run1 (core (upward v)) (ready a b (t+2) l r) (trial (a+b+2) t l r) := by
  let lhs := one a (false::l)
  let rhs := one (t+1) (false::r)
  have sweepC := Go.sweepL (show act (core (upward v)) 2 true=some (false,false,2) from rfl)
    (b+1) (false::lhs) rhs
  have bridge : Go (core (upward v)) 1 (L 2 (false::lhs) (zero (b+1) rhs))
      (R 4 (true::lhs) (zero (b+1) rhs)) := rfl
  have fill := fillBlock v a (b+1) l rhs
  rw [show a+(b+1)+1=a+b+2 by omega] at fill
  exact (Run1.ofGo (by omega) (sweepC.plus bridge)).trans_run fill

theorem upwardMore (d t : ℕ) (l r : Bits) :
    Go (core (upward v)) (d+5) (trial (d+1) (t+1) l r)
      (tick 0 d 0 t l r) := by
  let tail := false::one t (false::r)
  have pre : Go (core (upward v)) 2 (trial (d+1) (t+1) l r)
      (R 11 (one (d+1) (false::l)) (true::tail)) := rfl
  exact (pre.plus (reset (upward v) (d+1) l tail)).time (by omega)

theorem upwardGate : Gate (upward v) primeExit where
  more := by
    intro a b t l r
    exact (upwardIn v a b (t+1) l r).trans_run (Run.ofGo (upwardMore v (a+b+1) t l r))
  last := by
    intro b l r
    have h : Run1 (core (upward v)) (ready 0 b 2 l r) (trial (b+2) 0 l r) := by
      simpa only [Nat.zero_add] using upwardIn v 0 b 0 l r
    exact h.trans_run ⟨1,rfl⟩

theorem upwardClassify (n : ℕ) (hn : 2 ≤ n) (l r : Bits) :
    Run1 (core (upward v)) (start n l r)
      (if n.Prime then primeExit n l r else factorExit n n.minFac l r) :=
  (upwardGate v).exit n hn l r

end TM17.Up
#print axioms TM17.Up.upwardClassify
