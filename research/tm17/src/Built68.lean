import Gates68
/-! Exact exits of WONDER662's Core13_Halt. Only M0 is reserved as a
halt. The proof works for all settings of the other controller hooks. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace TM17.Up

def builtExit (n : ℕ) (l r : Bits) :=
  R (3 : Fin 17) (false::one (n-1) (false::false::l)) (false::r)

def atD (a b t : ℕ) (l r : Bits) :=
  R (3 : Fin 17) (false::one b (false::one a (false::l))) (one t (false::r))

variable (u : Hooks)

theorem builtIn (a b t : ℕ) (l r : Bits) :
    Go (core (built u)) 2 (ready a b (t+2) l r) (atD a (b+1) t l r) := rfl

theorem builtMore (a b t : ℕ) (l r : Bits) :
    Go (core (built u)) (a+b+4) (atD a b (t+1) l r)
      (tick 0 (a+b) 0 t l r) := by
  let tail := true::false::one t (false::r)
  let lhs := false::one a (false::l)
  have beginD : Go (core (built u)) 2 (atD a b (t+1) l r)
      (L 4 (one b lhs) tail) := rfl
  have sweepE := Go.sweepL (show act (core (built u)) 4 true=some (false,false,4) from rfl)
    b lhs tail
  have bridge : Go (core (built u)) 1 (L 4 lhs (zero b tail))
      (L 1 (one a (false::l)) (false::zero b tail)) := rfl
  have sweepB := Go.sweepL (show act (core (built u)) 1 true=some (false,false,1) from rfl)
    a (false::l) (false::zero b tail)
  have last : Go (core (built u)) 1 (L 1 (false::l) (zero a (false::zero b tail)))
      (tick 0 (a+b) 0 t l r) := by
    change Go _ 1 (L 1 (false::l) (rep false a (rep false (b+1) tail))) _
    rw [rep_add,show a+(b+1)=a+b+1 by omega]
    rfl
  exact ((((beginD.plus sweepE).plus bridge).plus sweepB).plus last).time (by omega)

theorem builtGate : Gate (built u) builtExit where
  more := by
    intro a b t l r
    have h := builtMore u a (b+1) t l r
    rw [show a+(b+1)=a+b+1 by omega] at h
    exact Run1.ofGo (by omega) ((builtIn u a b (t+1) l r).plus h)
  last := by
    intro b l r
    exact Run1.ofGo (by decide) (builtIn u 0 b 0 l r)

theorem builtClassify (n : ℕ) (hn : 2 ≤ n) (l r : Bits) :
    Run1 (core (built u)) (start n l r)
      (if n.Prime then builtExit n l r else factorExit n n.minFac l r) :=
  (builtGate u).exit n hn l r

def seg (n : ℕ) (l r : Bits) :=
  R (13 : Fin 17) (false::l) (one (n+1) (false::r))

theorem openSeg (n : ℕ) (l r : Bits) :
    Go (core (built u)) 1 (seg n l r) (start n l r) := rfl

theorem primeSeg {n : ℕ} (h : n.Prime) (l r : Bits) :
    Run1 (core (built u)) (seg n l r) (builtExit n l r) :=
  (Run.ofGo (openSeg u n l r)).trans_run1 ((builtGate u).prime h l r)

theorem compositeSeg {n : ℕ} (hn : 2 ≤ n) (h : ¬n.Prime) (l r : Bits) :
    Run1 (core (built u)) (seg n l r) (factorExit n n.minFac l r) :=
  (Run.ofGo (openSeg u n l r)).trans_run1 ((builtGate u).composite hn h l r)

theorem units (q : ℕ) : run (core (built u)) (pair 13 1 q) 2=some (output 12 (q+1)) :=
  two_step (m:=2) rfl rfl q

theorem stops (n : ℕ) : step (core (built u)) (output 12 n)=none :=
  output_halt rfl n

end TM17.Up
#print axioms TM17.Up.builtClassify
#print axioms TM17.Up.primeSeg
#print axioms TM17.Up.compositeSeg
#print axioms TM17.Up.units
#print axioms TM17.Up.stops
