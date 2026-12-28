import RelayBudget
/-! Swapping A and B, including all transition destinations, makes the
start state 0. The input tape is unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace TM17.Relay

def permute (s : Fin 17) : Fin 17 := if s=0 then 1 else if s=1 then 0 else s

theorem involution : ∀ s, permute (permute s)=s := by decide +kernel

def changeState (c : Config 17) : Config 17 := (permute c.1,c.2)

def changeMove (a : Move 17) : Move 17 := (a.1,a.2.1,permute a.2.2)

def machine0 : Machine 17
  | 0 => (some (false,true,0),some (true,false,12))
  | 1 => (some (false,true,10),some (false,true,1))
  | 2 => (some (true,false,9),some (true,false,15))
  | 3 => (some (false,true,4),some (true,true,8))
  | 4 => (some (false,true,4),some (true,true,14))
  | 5 => (some (false,false,12),some (false,true,5))
  | 6 => (some (true,false,6),some (false,false,7))
  | 7 => (some (true,false,8),some (true,false,7))
  | 8 => (some (false,true,11),some (true,true,1))
  | 9 => (some (false,false,9),some (true,true,16))
  | 10 => (some (false,true,3),some (true,true,13))
  | 11 => (some (true,true,5),some (true,true,11))
  | 12 => (some (false,false,6),some (true,true,0))
  | 13 => (some (false,true,0),some (false,true,13))
  | 14 => (some (false,true,4),some (true,false,2))
  | 15 => (some (false,false,15),some (false,false,2))
  | _ => (some (false,true,11),none)

def start0 : Config 17 := (0,stream.2)

theorem initial0 : start0=changeState stream := rfl

theorem actions0 : ∀ s : Fin 17, ∀ bit : Bool,
    act machine0 (permute s) bit = (act machine s bit).map changeMove := by decide +kernel

theorem step0 (x : Config 17) :
    step machine0 (changeState x)=(step machine x).map changeState := by
  change (act machine0 (permute x.1) (x.2 0)).map (advanceView (changeState x))=_
  rw [actions0,stepView]
  cases act machine x.1 (x.2 0) <;> rfl

theorem run0 (x : Config 17) (t : ℕ) :
    run machine0 (changeState x) t=(run machine x t).map changeState := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (run machine0 (changeState x) t).bind (step machine0) =
      ((run machine x t).bind (step machine)).map changeState
    rw [ih]
    cases run machine x t with
    | none => rfl
    | some y => exact step0 y

def HaltAt0 (c : Config 17) (t : ℕ) : Prop :=
  ∃ y, run machine0 c t=some y ∧ step machine0 y=none

theorem haltAt0Iff (x : Config 17) (t : ℕ) :
    HaltAt0 (changeState x) t ↔ HaltAt x t := by
  constructor
  · rintro ⟨y,path,dead⟩
    rw [run0] at path
    cases h : run machine x t with
    | none => rw [h] at path;contradiction
    | some u =>
      rw [h] at path
      have eq : changeState u=y := Option.some.inj path
      rw [←eq,step0] at dead
      refine ⟨u,h,?_⟩
      cases g : step machine u with
      | none => rfl
      | some a => rw [g] at dead;contradiction
  · rintro ⟨y,path,dead⟩
    exact ⟨changeState y,by rw [run0,path];rfl,by rw [step0,dead];rfl⟩

theorem startIff (t : ℕ) : HaltAt0 start0 t ↔ HaltAt stream t := haltAt0Iff stream t

theorem budget0 {t : ℕ} (h : HaltAt0 start0 t) :
    ∃ n : ℕ, Bad n ∧ n≤2*t+4 := budget ((startIff t).mp h)

theorem machine0Spec :
    ((∃ t, HaltAt0 start0 t) ↔ (∃ n, Bad n)) ∧
      (∀ t, HaltAt0 start0 t → ∃ n, Bad n ∧ n≤2*t+4) := by
  constructor
  · exact (exists_congr startIff).trans haltBad
  · exact fun _ h => budget0 h

/-- Under the actual blank convention the start state just moves right.
A nonblank input cannot be dropped from this result. -/
theorem blank0 (t : ℕ) : run machine0 (blank 0) t=some (blank 0) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (run machine0 (blank 0) t).bind (step machine0)=_
    rw [ih,Option.bind_some]
    apply congrArg some
    apply Prod.ext
    · rfl
    · funext i
      simp [blank]

end TM17.Relay
#print axioms TM17.Relay.actions0
#print axioms TM17.Relay.run0
#print axioms TM17.Relay.haltAt0Iff
#print axioms TM17.Relay.budget0
#print axioms TM17.Relay.machine0Spec
#print axioms TM17.Relay.blank0
