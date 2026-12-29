import TwigRows
/-! Wake17 keeps each defined Twig16 transition and fills C0.
The additional final state Q supplies a launch on 0 and stops on 1. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
namespace TM17.Wake
def machine : Machine 17
  | 0 => (some (false,true,0),some (false,true,10))
  | 1 => (some (false,false,12),some (false,true,1))
  | 2 => (some (false,true,16),some (false,true,15))
  | 3 => (some (true,true,2),some (true,false,14))
  | 4 => (some (true,false,1),some (false,true,4))
  | 5 => (some (false,true,5),some (true,false,12))
  | 6 => (some (false,false,6),some (true,false,7))
  | 7 => (some (false,false,8),some (false,false,7))
  | 8 => (some (false,true,11),some (true,true,0))
  | 9 => (some (true,false,9),some (true,false,4))
  | 10 => (some (true,true,13),some (false,true,3))
  | 11 => (some (true,true,11),some (true,true,5))
  | 12 => (some (true,false,6),some (true,true,13))
  | 13 => (some (false,true,13),some (false,true,1))
  | 14 => (some (true,false,14),some (true,true,2))
  | 15 => (some (true,false,9),some (true,true,4))
  | _ => (some (false,true,14),none)

def inc (s : Fin 16) : Fin 17 := ⟨s.val,by omega⟩
def up (x : Tape 16) : Tape 17 := ⟨inc x.s,x.left,x.here,x.right⟩
def extend (a : Move 16) : Move 17 := (a.1,a.2.1,inc a.2.2)

theorem single : ∀ s b, act machine s b=none ↔ s=16 ∧ b=true := by decide +kernel

theorem rules : ∀ s b, ((act Twig.machine s b).map extend).isSome →
    act machine (inc s) b=(act Twig.machine s b).map extend := by decide +kernel

theorem move (x : Tape 16) (a : Move 16) :
    moveTape (up x) (extend a)=up (moveTape x a) := by
  obtain ⟨v,b,t⟩ := a
  cases b <;> rfl

theorem simStep {x y : Tape 16} (h : finiteStep Twig.machine x=some y) :
    finiteStep machine (up x)=some (up y) := by
  change (act Twig.machine x.s x.here).map (moveTape x)=some y at h
  change (act machine (inc x.s) x.here).map (moveTape (up x))=some (up y)
  cases he : act Twig.machine x.s x.here with
  | none => rw [he] at h;contradiction
  | some a =>
    rw [he] at h
    have g := rules x.s x.here (by rw [he];rfl)
    rw [g,he]
    simp only [Option.map_some,Option.some.injEq] at h ⊢
    rw [move,h]

theorem sim {x y : Tape 16} {t : ℕ} (h : Go Twig.machine t x y) :
    Go machine t (up x) (up y) := by
  induction t generalizing y with
  | zero =>
    have e : some x=some y := h
    rw [Option.some.inj e]
    rfl
  | succ t ih =>
    change (iterate Twig.machine x t).bind (finiteStep Twig.machine)=some y at h
    change (iterate machine (up x) t).bind (finiteStep machine)=some (up y)
    cases e : iterate Twig.machine x t with
    | none => rw [e] at h;contradiction
    | some a =>
      rw [e] at h
      have g : iterate machine (up x) t = some (up a) := ih e
      rw [g]
      exact simStep (x:=a) h

end TM17.Wake
#print axioms TM17.Wake.single
#print axioms TM17.Wake.sim
