import Counter68
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace TM17.Up

abbrev Exit := ℕ → Bits → Bits → Tape 17

def result (fin : Exit) (n : ℕ) (l r : Bits) :=
  if n.Prime then fin n l r else factorExit n n.minFac l r

structure Cycle (v : Ports) (fin : Exit) : Prop where
  advance : ∀ (a b t : ℕ) (l r : Bits),
    Run1 (core v) (fork a (b+1) (t+1) l r) (tick 0 (a+b+2) 0 t l r)
  finish : ∀ (b : ℕ) (l r : Bits),
    Run1 (core v) (fork 0 (b+1) 0 l r) (fin (b+3) l r)

/-- Each miss advances the divisor by one. The first hit on a composite
therefore identifies its smallest prime factor, including for squares. -/
theorem classify {v : Ports} {fin : Exit} (c : Cycle v fin)
    (n d t : ℕ) (l r : Bits) (hn : n=d+t+1) (hd : 2 ≤ d) (hb : d ≤ n.minFac) :
    Run1 (core v) (tick 0 (d-1) 0 t l r) (result fin n l r) := by
  induction t using Nat.strong_induction_on generalizing d with
  | ind t ih =>
    have g := rounds v d t l r hd
    have hmod := Nat.mod_lt t (show 0<d by omega)
    have eq : d-1-t%d = 0 ↔ d ∣ n := by rw [hn]; exact last_residue hd
    by_cases h : d-1-t%d=0
    · have he : n.minFac=d := le_antisymm (Nat.minFac_le_of_dvd hd (eq.mp h)) hb
      have hc : ¬n.Prime := fun hp => by have := hp.minFac_eq; omega
      rw [result, ite_eq_right hc, he, factorExit, show n-d+1=t+2 by omega]
      rw [h, show t%d=d-1 by omega] at g
      exact g
    · have lt : d < n.minFac := by
        apply lt_of_le_of_ne hb
        intro he
        apply h
        rw [eq, he]
        exact n.minFac_dvd
      obtain ⟨b,he⟩ := Nat.exists_eq_succ_of_ne_zero h
      rw [he] at g
      apply g.trans_run
      cases t with
      | zero =>
        have le := Nat.minFac_le (n:=n) (by omega)
        have hp := Nat.prime_def_minFac.mpr (show 2≤n ∧ n.minFac=n by omega)
        rw [Nat.zero_mod] at he ⊢
        rw [result, ite_eq_left hp, show n=b+3 by omega]
        exact (c.finish b l r).run
      | succ t =>
        have g' := c.advance ((t+1)%d) b t l r
        rw [show (t+1)%d+b+2=d by omega] at g'
        exact (g'.trans_run (ih t (by omega) (d+1) (by omega) (by omega) lt).run).run
end TM17.Up
#print axioms TM17.Up.classify
