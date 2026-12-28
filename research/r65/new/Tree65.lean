import RMask64
/-! A binary decision tree routes each quadruple to a small set of cuts.
Skipping a matching leaf may weaken the filter, but cannot reject a
solution. Every leaf still checks every instruction it uses. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Goldbach18.Tree65
open Cross49 Masks61 RMask64

inductive Axis
  | g | k | l | m

def get (q : RMask64.Row) : Axis → Digit
  | .g => q.1
  | .k => q.2.1
  | .l => q.2.2.1
  | .m => q.2.2.2

inductive Tree
  | leaf (d : Log)
  | fork (i : Axis) (v : Digit) (lt ge : Tree)
  | both (l r : Tree)

def test (s : Start) : Tree → Bool
  | .leaf d => audit s d
  | .fork _ _ l r => test s l && test s r
  | .both l r => test s l && test s r

def cuts (q : RMask64.Row) : Tree → ℕ
  | .leaf d => removed d q
  | .fork i v l r => if get q i < v then cuts q l else cuts q r
  | .both l r => cuts q l ||| cuts q r

variable {s : Start} {w : Word} {z : Fin 18} {T U : Tree}

theorem combine (a : test s T=true) (b : test s U=true) : test s (.both T U)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨a,b⟩

theorem denied (ok : test s T=true) (h : w ∈ space (plan s true true))
    (v : Valid (machine w) 14 z) : (cuts (row w) T).testBit (w 34).val=false := by
  induction T with
  | leaf d => exact RMask64.union (s:=s) (D:=d) ok h v
  | fork i a l r hl hr =>
    rw [test,Bool.and_eq_true] at ok
    rw [cuts]
    split
    · exact hl ok.1
    exact hr ok.2
  | both l r hl hr =>
    rw [test,Bool.and_eq_true] at ok
    rw [cuts,Nat.testBit_or,hl ok.1,hr ok.2]
    rfl

end Goldbach18.Tree65
#print axioms Goldbach18.Tree65.combine
#print axioms Goldbach18.Tree65.denied
