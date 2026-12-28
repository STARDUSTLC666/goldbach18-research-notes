import Narrow63
/-! Split the candidate space according to which of G0 and K0 remains
unchanged. The fourth possibility is already impossible by R62. -/
set_option autoImplicit false
namespace Goldbach18.Count64
open Masks61 Cross49 Four62 Graph63

inductive Branch
  | g
  | k
  | all
  deriving DecidableEq

def InBranch (b : Branch) (w : Word) : Prop :=
  match b with
  | .g => w 12=59 ∧ w 20≠64
  | .k => w 12≠59 ∧ w 20=64
  | .all => w 12≠59 ∧ w 20≠64

instance (b : Branch) (w : Word) : Decidable (InBranch b w) := by
  cases b <;> unfold InBranch <;> infer_instance

def pool (s : Start) (b : Branch) : Allow :=
  let r := Join63.mask s
  { g := r.g.filter (fun x => if b=.g then decide (x=59) else decide (x≠59))
    k := r.k.filter (fun x => if b=.k then decide (x=64) else decide (x≠64))
    l := r.l
    m := r.m }

def Fits (s : Start) (b : Branch) (A : Net) :=
  ∀ {w : Word} {z : Fin 18}, w ∈ space (plan s true true) →
    Valid (machine w) 14 z → InBranch b w → Good A (w 12) (w 20) (w 22) (w 24)

def volume (s : Start) (b : Branch) (A : Net) :=
  let d := pool s b
  cost A d.g d.k d.l d.m

theorem pass_iff (s : Start) (b : Branch) (w : Word) :
    Pass (pool s b) w ↔ Pass (Join63.mask s) w ∧ InBranch b w := by
  cases b <;> simp [pool,Pass,InBranch] <;> tauto

end Goldbach18.Count64
#print axioms Goldbach18.Count64.pass_iff
