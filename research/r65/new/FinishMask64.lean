import GrowFast64
import GrowMid64
import Zig64
/-! Terminal masks for the two expanding families. A preceding row
enumeration can discharge the final stage with the Boolean 'exhausts'. -/
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 12000
namespace Goldbach18.FinishMask64
open Cross49 Masks61 RMask64

def strike (s : Start) (q : RMask64.Row) : ℕ :=
  match s with
  | .one => 0
  | .fast => Grow64.bits Grow64.fast q
  | .mid => Grow64.bits Grow64.mid q ||| mask Zig64.special q

abbrev Table := List (RMask64.Row × ℕ)

def exhausts (s : Start) (R : Table) : Bool :=
  R.all fun u => u.2==0 || (u.2 &&& strike s u.1)==u.2

variable {w : Word} {z : Fin 18} {s : Start} {R : Table}

theorem special (h : w ∈ space (plan .mid true true))
    (b : (mask Zig64.special (row w)).testBit (w 34).val=true) : ¬Valid (machine w) 14 z := by
  have a : Grow64.Contains Zig64.core (machine (Change62.partialWord (fix .mid Zig64.special))) :=
    by decide +kernel
  exact Zig64.reject (e:=id) (z:=z) (Grow64.transfer (Change62.covered (member h b)) a)

theorem denied (h : w ∈ space (plan s true true)) (v : Valid (machine w) 14 z) :
    (strike s (row w)).testBit (w 34).val=false := by
  cases s with
  | one => exact Nat.zero_testBit _
  | fast =>
    cases e : (strike .fast (row w)).testBit (w 34).val
    · rfl
    exact False.elim (Grow64.fastReject (w:=w) (z:=z) h e v)
  | mid =>
    cases e : (strike .mid (row w)).testBit (w 34).val
    · rfl
    rw [strike,Nat.testBit_or,Bool.or_eq_true] at e
    rcases e with t|t
    · exact False.elim (Grow64.midReject (w:=w) (z:=z) h t v)
    exact False.elim (special (w:=w) (z:=z) h t v)

theorem done (ok : exhausts s R=true) (h : w ∈ space (plan s true true))
    (inList : ∃ u ∈ R, row w=u.1 ∧ u.2.testBit (w 34).val=true) :
    ¬Valid (machine w) 14 z := by
  intro v
  obtain ⟨u,b,e,a⟩ := inList
  have g := List.all_eq_true.mp ok u b
  simp only [Bool.or_eq_true,beq_iff_eq] at g
  rcases g with zero|used
  · rw [zero,Nat.zero_testBit] at a
    contradiction
  have f := congrArg (fun m : ℕ => m.testBit (w 34).val) used
  change (u.2 &&& strike s u.1).testBit _=u.2.testBit _ at f
  rw [Nat.testBit_and,← e,denied h v,a] at f
  contradiction

end Goldbach18.FinishMask64
#print axioms Goldbach18.FinishMask64.special
#print axioms Goldbach18.FinishMask64.denied
#print axioms Goldbach18.FinishMask64.done
