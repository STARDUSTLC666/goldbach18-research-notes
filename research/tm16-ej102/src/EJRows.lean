import EJCore
import EJArithmetic
/-! Exact arithmetic return map with arbitrary prior history. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace TM102.EJ
open ZeroStart

def history (n : ℕ) (l : Bits) :=
  if (rest n).Prime then l else block (pick n-1) l

def spare (n : ℕ) (r : Bits) :=
  if (rest n).Prime then r else false::r

def rowFrom (n u : ℕ) := if (n-pick u).Prime then n+2 else n-pick u+1
def historyFrom (n u : ℕ) (l : Bits) :=
  if (n-pick u).Prime then l else block (pick u-1) l
def spareFrom (n u : ℕ) (r : Bits) :=
  if (n-pick u).Prime then r else false::r

theorem capChoice (u : ℕ) (hu : 5 ≤ u) :
    3 ≤ pick u ∧ (pick u).Prime ∧ pick u ≤ u-2 :=
  ⟨maximal (by decide) (by omega),
   Nat.findGreatest_spec (P:=Nat.Prime) (show 3 ≤ u-2 by omega) (by decide),
   Nat.findGreatest_le _⟩

/-- u-2 is the initial cap on the first operand. It need not equal n-2. -/
theorem scanBelow (n u p q : ℕ) (l r : Bits) (hu : 5 ≤ u)
    (lo : pick u ≤ p) (cap : p ≤ u-2) (hi : 2 ≤ q) (sz : p+q=n) :
    ZeroStart.Path (tick prog) (point p q l (pad false 2 r))
      (point (rowFrom n u-2) 2 (historyFrom n u l) (spareFrom n u r)) := by
  obtain ⟨pl,pp,pu⟩ := capChoice u hu
  induction p using Nat.strongRecOn generalizing q with
  | ind p ih =>
    let tail := pad false 2 r
    obtain ⟨a,s,hit,left,start⟩ := fullTrial core p (p-2) 0
      l (block (q-1) tail) (by omega) (by omega)
    change ZeroStart.Path (tick prog) (point p q l (pad false 2 r)) (flag s a l (block (q-1) tail)) at start
    apply start.trans
    cases a with
    | succ a =>
      have np : ¬p.Prime := mt hit.prime.mp (by omega)
      have ne : p ≠ pick u := by intro eq;rw [eq] at np;contradiction
      have back := leftBack s a (p-3) (q-1) l tail (by omega)
      rw [show p-3+2=p-1 by omega,show q-1+2=q+1 by omega] at back
      exact back.trans (ih (p-1) (by omega) (q+1) (by omega) (by omega) (by omega) (by omega))
    | zero =>
      have lp := hit.prime.mpr rfl
      have max := maximal lp (show p ≤ u-2 by omega)
      have eqp : pick u=p := by omega
      have eqq : n-pick u=q := by omega
      have test := positive s (q-2) l tail
      rw [show q-2+1=q-1 by omega,show s+1=p by omega,show q-2+2=q by omega] at test
      apply test.trans
      obtain ⟨b,z,hb,right,run⟩ := fullTrial core q (q-2) 0
        (block (p-1) l) tail (by omega) (by omega)
      change ZeroStart.Path (tick prog) (other p q l tail) (flag z b (block (p-1) l) tail) at run
      apply run.trans
      unfold historyFrom spareFrom rowFrom
      rw [eqq,eqp]
      cases b with
      | zero =>
        have rp := hb.prime.mpr rfl
        rw [ite_eq_left rp,ite_eq_left rp,ite_eq_left rp,show z=q-1 by omega,show n+2-2=p+q by omega]
        exact rise _ _ _ _ lp (by omega) (by omega)
      | succ b =>
        have np : ¬q.Prime := mt hb.prime.mp (by omega)
        have n2 : q ≠ 2 := by intro eq;rw [eq] at np;exact np (by decide)
        have n3 : q ≠ 3 := by intro eq;rw [eq] at np;exact np (by decide)
        rw [ite_eq_right np,ite_eq_right np,ite_eq_right np,show q+1-2=q-1 by omega]
        exact reset z b p q l (false::r) right (by omega)

theorem scan (n p q : ℕ) (l r : Bits) (hn : 5 ≤ n)
    (lo : pick n ≤ p) (hi : 2 ≤ q) (sz : p+q=n) :
    ZeroStart.Path (tick prog) (point p q l (pad false 2 r))
      (point (rowNext n-2) 2 (history n l) (spare n r)) :=
  scanBelow n n p q l r hn lo (by omega) hi sz

theorem fromBound (n u : ℕ) (hu : 5 ≤ u) (hn : u ≤ n) :
    5 ≤ rowFrom n u ∧ rowFrom n u%2 = n%2 := by
  obtain ⟨pl,pp,pu⟩ := capChoice u hu
  have po := pp.eq_two_or_odd
  unfold rowFrom
  split
  · omega
  · rename_i np
    have n2 : n-pick u ≠ 2 := by intro eq;rw [eq] at np;exact np (by decide)
    have n3 : n-pick u ≠ 3 := by intro eq;rw [eq] at np;exact np (by decide)
    omega

end TM102.EJ
#print axioms TM102.EJ.scanBelow
#print axioms TM102.EJ.scan
