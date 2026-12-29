import ProbeTape
import QueueColor
/-! A matching classifier, with ten working states and one observation
label. The upper bound is valid on every input n ≥ 2. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace TM17.Probe
open Split (mark)

def Classifier (w : ℕ) : Prop :=
  7<w ∧ ∃ (m : Machine (w+1)) (s : Fin (w+1)), s.val=1 ∧ Extends (code m) core ∧
  ∀ n : ℕ, 3≤n → Odd n → Reports m s n (!decide (Nat.Prime n))

def ten : Machine (10+1)
  | 0 => (some (true,true,0),some (true,true,8))
  | 1 => (some (false,false,7),some (false,true,1))
  | 2 => (some (false,true,2),some (true,false,7))
  | 3 => (some (false,false,3),some (true,false,4))
  | 4 => (some (false,false,4),some (false,false,5))
  | 5 => (some (false,true,0),some (true,true,6))
  | 6 => (some (false,true,6),some (true,true,2))
  | 7 => (some (true,false,3),some (true,true,1))
  | 8 => (some (true,true,9),some (true,true,10))
  | 9 => (some (false,true,9),some (false,true,1))
  | _ => (none,none)

def colors : QueueColor.Code := ⟨true,true,false,false,false,true⟩
def labels : QueueColor.Labels 11 := ⟨0,1,10,2,3,4,5,8,6,7,7,9⟩
theorem rules : QueueColor.Rules colors labels (cut ten) := by constructor <;> rfl

theorem ten_extends : Extends (code ten) core := by
  intro i h
  have small : i<16 := by
    by_contra k
    obtain ⟨j, rfl⟩ : ∃ j, i = j+16 := ⟨i-16, by omega⟩
    exact h rfl
  have f : ∀ j : Fin 16, core j.val ≠ 40 → code ten j.val=core j.val := by decide +kernel
  exact f ⟨i,small⟩ h

theorem length_rep (b : Bool) (k : ℕ) (l : Bits) :
    (rep b k l).length = k+l.length := by
  induction k with
  | zero => simp [rep_zero]
  | succ k ih => rw [rep_succ,List.length_cons,ih]; omega

theorem upper {n : ℕ} (hn : 2≤n) :
    Reports ten 1 n (!decide (Nat.Prime n)) := by
  obtain ⟨mk,path⟩ := QueueColor.test rules hn [] []
  have e : QueueColor.trial colors labels (n-2) 0 [] []=source 1 n := by
    unfold source QueueColor.trial
    rw [show n-2+1=n-1 by omega]
    rfl
  rw [e] at path
  refine ⟨_,_,path,?_,rfl,?_⟩
  · have le := mk.proper
    unfold QueueColor.gate source width
    cases h : mark n with
    | zero => simp [R,length_rep,TM17.zero];omega
    | succ a =>
      rw [rep_succ]
      simp [R,length_rep,TM17.zero]
      omega
  · rw [show decide (Nat.Prime n) = decide (mark n=0) from decide_eq_decide.mpr mk.zero.symm]
    cases mark n <;> rfl

theorem ten_works : Classifier 10 :=
  ⟨by decide,ten,1,rfl,ten_extends,fun _ h _ => upper (by omega)⟩

end TM17.Probe
#print axioms TM17.Probe.upper
#print axioms TM17.Probe.ten_works
