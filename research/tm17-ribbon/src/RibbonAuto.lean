import RibbonSpec
/-! The new machine extends all defined transitions of Ribbon14.
A and E are swapped so the start state is zero in both modes.
The sole undefined action on this table is O1.
1RJ1RA_0LM0RB_1RO0RE_1RC1RA_1RE1RK_0RF1LM_0LG1LH_0LH0LI_0RE1RL_1RD1RJ_1RN1RD_0RL1RF_1LG1RB_0RN0RB_0LP---_0RI1LP
-/
set_option autoImplicit false
set_option maxHeartbeats 4300000
namespace TM17.Ribbon.Auto

def machine : Machine 16
  | 0 => (some (true,true,9),some (true,true,0))
  | 1 => (some (false,false,12),some (false,true,1))
  | 2 => (some (true,true,14),some (false,true,4))
  | 3 => (some (true,true,2),some (true,true,0))
  | 4 => (some (true,true,4),some (true,true,10))
  | 5 => (some (false,true,5),some (true,false,12))
  | 6 => (some (false,false,6),some (true,false,7))
  | 7 => (some (false,false,7),some (false,false,8))
  | 8 => (some (false,true,4),some (true,true,11))
  | 9 => (some (true,true,3),some (true,true,9))
  | 10 => (some (true,true,13),some (true,true,3))
  | 11 => (some (false,true,11),some (true,true,5))
  | 12 => (some (true,false,6),some (true,true,1))
  | 13 => (some (false,true,13),some (false,true,1))
  | 14 => (some (false,false,15),none)
  | _ => (some (false,true,8),some (true,false,15))

def ids : QueueColor.Labels 16 := ⟨4,1,3,5,6,7,8,10,11,12,12,13⟩

theorem rules : QueueColor.Rules code ids machine := by constructor <;> rfl

def embed (s : Fin 14) : Fin 16 := if s=0 then 4 else if s=4 then 0 else s.castSucc.castSucc
def liftC (x : Config 14) : Config 16 := (embed x.1,x.2)
def liftT (x : Tape 14) : Tape 16 := ⟨embed x.s,x.left,x.here,x.right⟩

theorem includeAll : ∀ (s : Fin 14) (b : Bool),
    act table s b = none ∨
      act machine (embed s) b = (act table s b).map (change embed) := by decide

theorem includeStep {x y : Config 14} (h : step table x=some y) :
    step machine (liftC x)=some (liftC y) := by
  obtain ⟨⟨ink,dir,s⟩,a,rfl⟩ := Option.map_eq_some_iff.mp h
  change act table x.1 (x.2 0) = some (ink,dir,s) at a
  have e := (includeAll x.1 (x.2 0)).resolve_left (by rw [a];simp)
  rw [a] at e
  unfold step liftC
  simp only
  unfold act at e
  rw [e]
  rfl

theorem includeRun {x y : Config 14} {t : ℕ} (h : run table x t=some y) :
    run machine (liftC x) t=some (liftC y) := by
  induction t generalizing y with
  | zero =>
    change some x=some y at h
    cases h
    rfl
  | succ t ih =>
    rw [run_add] at h ⊢
    cases e : run table x t with
    | none => rw [e] at h;contradiction
    | some z =>
      rw [e] at h
      rw [ih e]
      exact includeStep (x:=z) h

theorem includeGo {x y : Tape 14} {t : ℕ} (h : Go table t x y) :
    run machine (view (liftT x)) t=some (view (liftT y)) :=
  includeRun (iterate_sound h)

end TM17.Ribbon.Auto
#print axioms TM17.Ribbon.Auto.rules
#print axioms TM17.Ribbon.Auto.includeGo
