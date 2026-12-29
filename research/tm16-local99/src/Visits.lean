import Unary
/-! Five harmless Q visits used as negative examples. Each run is
checked with the observer active, so no prior signal was possible. -/
set_option autoImplicit false
set_option maxRecDepth 45000
set_option maxHeartbeats 20000000
namespace TM16.Bridge
open ZeroStart S

def before (z : Zipper S) := ∃ t, trace t=some (view z) ∧ ∀ j, j≤t → ¬ Event j

theorem certified {z : Zipper S} {t : ℕ} (go : iter watch (seed D) t=some z)
    (safeNow : alarm z=false) : before z := by
  have seedEq : view (seed D)=blank := by
    refine Prod.ext rfl (funext fun j => ?_)
    cases j <;> rfl
  have h : iter observe blank t=some (view z) := by
    rw [←seedEq,iterObserve,go]
    rfl
  obtain ⟨run,nop⟩ := (agrees t _).mp h
  refine ⟨t,run,?_⟩
  intro j a
  rcases a.eq_or_lt with rfl|u
  · rintro ⟨x,e,v⟩
    rw [run] at e
    have h1 := (signalView z).mp ((Option.some.inj e).symm ▸ v)
    rw [safeNow] at h1
    contradiction
  exact nop j u

def z83 : Zipper S := ⟨Q,pad true 3 (pad false 5 []),[true,true]⟩
def z202 : Zipper S :=
  ⟨Q,[true,false,true,true,false,false,false],[false,true,false,true,true]⟩
def z450 : Zipper S :=
  ⟨Q,[true,true,true,false,true,true,false,false,false],[false,true,false,true,true]⟩
def z855 : Zipper S :=
  ⟨Q,[true,true,false,true,true,true,true,false,false,false],[false,true,true,false,true,true]⟩
def z1043 : Zipper S := ⟨Q,pad true 7 (pad false 5 []),pad true 4 []⟩

theorem good83 : before z83 := certified (t:=83) rfl rfl
theorem good202 : before z202 := certified (t:=202) rfl rfl
theorem good450 : before z450 := certified (t:=450) rfl rfl
theorem good855 : before z855 := certified (t:=855) rfl rfl
theorem good1043 : before z1043 := certified (t:=1043) rfl rfl

end TM16.Bridge
#print axioms TM16.Bridge.good1043
