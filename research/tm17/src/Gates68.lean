import Induction68
/-! A shared interface for the two #14508 trial engines. A fresh
input and a failed test enter the same state C, with a split counter
to the left. No assumption is made on the two exterior lists. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace TM17.Up

def ready (a b n : ℕ) (l r : Bits) :=
  R (2 : Fin 17) (one b (false::one a (false::l))) (one n (false::r))

lemma release (v : Ports) (a b s : ℕ) (l r : Bits) :
    Go (core v) 1 (fork a (b+1) s l r) (ready a (b+1) (s+2) l r) := rfl

structure Gate (v : Ports) (fin : Exit) : Prop where
  more : ∀ a b t l r, Run1 (core v) (ready a b (t+3) l r)
    (tick 0 (a+b+1) 0 t l r)
  last : ∀ b l r, Run1 (core v) (ready 0 b 2 l r) (fin (b+2) l r)

variable {v : Ports} {fin : Exit}

theorem Gate.cycle (g : Gate v fin) : Cycle v fin where
  advance := by
    intro a b t l r
    have h := g.more a (b+1) t l r
    rw [show a+(b+1)+1=a+b+2 by omega] at h
    exact (Run.ofGo (release v a b (t+1) l r)).trans_run1 h
  finish := by
    intro b l r
    exact (Run.ofGo (release v 0 b 0 l r)).trans_run1 (g.last (b+1) l r)

theorem Gate.exit (g : Gate v fin) (n : ℕ) (hn : 2 ≤ n) (l r : Bits) :
    Run1 (core v) (start n l r) (result fin n l r) := by
  obtain ⟨t,rfl⟩ : ∃ t, n=t+2 := ⟨n-2,by omega⟩
  cases t with
  | zero =>
    rw [result,ite_eq_left Nat.prime_two]
    exact g.last 0 l r
  | succ t =>
    have next := classify g.cycle (t+3) 2 t l r (by omega) (by decide)
      (Nat.minFac_prime (by omega)).two_le
    exact (g.more 0 0 t l r).trans_run next.run

theorem Gate.prime (g : Gate v fin) {n : ℕ} (h : n.Prime) (l r : Bits) :
    Run1 (core v) (start n l r) (fin n l r) := by
  have path := g.exit n h.two_le l r
  rw [result,ite_eq_left h] at path
  exact path

theorem Gate.composite (g : Gate v fin) {n : ℕ} (hn : 2 ≤ n) (h : ¬n.Prime) (l r : Bits) :
    Run1 (core v) (start n l r) (factorExit n n.minFac l r) := by
  have path := g.exit n hn l r
  rw [result,ite_eq_right h] at path
  exact path

end TM17.Up
#print axioms TM17.Up.Gate.exit
