import Restore41
/-! The side of the clean exit records the result of testing both blocks.
The separator is preserved even when the second block causes the return. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace Goldbach18.Mirror41
variable {k : ℕ} {M : Machine k}

structure Ports (M : Machine k) extends Restore M where
  z : Fin k
  xleft : act M qX true = some (true,false,z)
  zleft : act M z true = some (true,false,z)
  zback : act M z false = some (false,false,qX)

namespace Ports
variable (d : Ports M)

def left (p q : ℕ) (l r : Bits) :=
  R d.qO (false::l) (false::one (p+1) (false::one (q+1) (false::r)))

def right (p q : ℕ) (l r : Bits) :=
  R d.qO (false::one (q+1) (false::one (p+1) (false::false::l))) r

theorem across (n : ℕ) (l r : Bits) :
    Go M (n+2) (L d.qX (one (n+1) (false::l)) r)
      (L d.qX l (false::one (n+1) r)) := by
  have a := Go.stepL d.xleft (one n (false::l)) r
  have b := Go.sweepL d.zleft n (false::l) (true::r)
  have c := Go.stepL d.zback l (one (n+1) r)
  rw [rep_push] at b
  exact ((a.plus b).plus c).time (by omega)

theorem rejected (n : ℕ) (l r : Bits) (h : ¬(n+2).Prime) :
    Run1 M (d.entryCfg n l r) (L d.qX l (false::one (n+3) (false::r))) := by
  obtain ⟨j,s,e,_,_,run⟩ := d.compositeDivisor n h l r
  have u := d.across (s+2) l (one j (false::r))
  unfold one at u
  rw [rep_add,show s+2+1+j=n+3 by omega] at u
  exact run.trans_run (Run.ofGo u)

theorem miss (p q : ℕ) (l r : Bits) (h : ¬ ((p+2).Prime ∧ (q+2).Prime)) :
    Run1 M (pairTape d.qO (p+2) (q+2) (false::l) r)
      (d.left (p+2) (q+2) l r) := by
  have endstep := Go.stepR d.cX0 l (false::one (p+3) (false::one (q+3) (false::r)))
  by_cases a : (p+2).Prime
  · have x := d.prime p a (false::l) (one (q+3) (false::r))
    have y := d.rejected q (one (p+3) (false::false::l)) r (fun v => h ⟨a,v⟩)
    have z := d.across (p+2) (false::l) (false::one (q+3) (false::r))
    exact ((x.trans_run y.run).trans_run (Run.ofGo z)).trans_run (Run.ofGo endstep)
  exact (d.rejected p (false::l) (one (q+3) (false::r)) a).trans_run (Run.ofGo endstep)

theorem hit (p q : ℕ) (l r : Bits) (h : (p+2).Prime ∧ (q+2).Prime) :
    Run1 M (pairTape d.qO (p+2) (q+2) (false::l) r)
      (d.right (p+2) (q+2) l r) := by
  have x := d.prime p h.1 (false::l) (one (q+3) (false::r))
  have y := d.prime q h.2 (one (p+3) (false::false::l)) r
  exact x.trans_run y.run

end Ports
end Goldbach18.Mirror41
#print axioms Goldbach18.Mirror41.Ports.across
#print axioms Goldbach18.Mirror41.Ports.miss
#print axioms Goldbach18.Mirror41.Ports.hit
