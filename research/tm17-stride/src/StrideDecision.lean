import StrideGain
import Bound17
/-! A fixed 17-state machine on a supplied unary input. It stops on
the unrepresented sums and drifts to the right on every represented sum.
This section does not establish a blank-tape boot or a reset. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace TM17.Stride
open Dual (Slot Hole pair' signal terminal)
open Rows (HaltAt Bad Has)
variable {p q n t : ℕ}

theorem sameFirst (o : Slot) (old : Hole) (hp : p%2=1) (hq : 3≤q) (oq : q%2=1)
    (c : Config 17) :
    FirstSlot o (pair' p q) t c ↔
      Dual.FirstSlot old (pair' p q) (t + saved p q) c := by
  rw [firstSlotIff o hp hq oq,Dual.firstSlotIff old (by omega : 1≤p) (by omega : 2≤q),
    ←exactTime hp hq oq,Nat.add_right_cancel_iff]

def drift : Slot := some (false,true,9)
def fixed := board drift
def input (n : ℕ) := pair' (n-3) 3

def clearRight (c : Config 17) : Prop :=
  c.1 = 9 ∧ ∀ i : ℤ, 0≤i → c.2 i=false

theorem driftStep {x : Config 17} (hx : clearRight x) :
    ∃ y, step fixed x=some y ∧ clearRight y := by
  let y : Config 17 := (9,fun i => if i+1=0 then false else x.2 (i+1))
  refine ⟨y,?_,rfl,?_⟩
  · unfold step
    rw [hx.1,hx.2 0 (by omega)]
    rfl
  intro i hi
  change (if i+1=0 then false else x.2 (i+1))=false
  rw [ite_eq_right (by omega),hx.2 _ (by omega)]

theorem successLive (p q t : ℕ) :
    ∃ c, run fixed (signal p q) t=some c ∧ clearRight c := by
  induction t with
  | zero =>
    refine ⟨signal p q,rfl,rfl,?_⟩
    intro i hi
    apply decide_eq_false
    omega
  | succ t ih =>
    obtain ⟨c,e,h⟩ := ih
    obtain ⟨y,g,r⟩ := driftStep h
    refine ⟨y,?_,r⟩
    change (run fixed (signal p q) t).bind _ = _
    rw [e]
    exact g

theorem live (p q : ℕ) (t : ℕ) : ¬HaltAt fixed (signal p q) t := by
  rintro ⟨z,g,k⟩
  obtain ⟨c,e,h⟩ := successLive p q t
  obtain rfl := Option.some.inj (g.symm.trans e)
  obtain ⟨_,d,_⟩ := driftStep h
  rw [k] at d
  contradiction

theorem failedRow (hn : 6≤n) (even : n%2=0) (bad : ¬Has n) :
    Exhausted drift (n-3) 3 := by
  apply (exhaustedIff drift (by omega : (n-3)%2=1) (by decide : 3≤3) (by decide)).mpr
  intro a
  exact bad ((sumIff drift hn even).mp
    ((visitIff drift (by omega : (n-3)%2=1) (by decide : 3≤3) (by decide)).mpr a))

theorem haltImpliesBad (hn : 6≤n) (even : n%2=0) (h : HaltAt fixed (input n) t) :
    Bad n := by
  refine (Rows.badIff n).mpr ⟨by omega,even,?_⟩
  intro good
  obtain ⟨z,e,k⟩ := h
  rcases lineAlternative drift (by omega : (n-3)%2=1) (by decide : 3≤3) (by decide) with
    ⟨a,b,_,w⟩ | ⟨absent,_⟩
  · have path : reaches fixed (input n) (signal a b) :=
      ⟨_,lineTime_pos (by omega : (n-3)%2=1) _,w.path⟩
    obtain ⟨j,_,r⟩ := Rows.shortens path e k
    exact live a b j ⟨z,r,k⟩
  exact absent ((visitIff drift (by omega : (n-3)%2=1) (by decide : 3≤3) (by decide)).mp
    ((sumIff drift hn even).mpr good))

theorem haltIff (hn : 6≤n) (even : n%2=0) :
    (∃ t, HaltAt fixed (input n) t) ↔ Bad n := by
  constructor
  · rintro ⟨_,h⟩
    exact haltImpliesBad hn even h
  intro bad
  have r := failedRow hn even ((Rows.badIff n).mp bad).2.2
  exact ⟨_,_,r.path,r.stop⟩

theorem budget (hn : 6≤n) (even : n%2=0) (h : HaltAt fixed (input n) t) :
    n≤2*t+4 := by
  have bad := ((Rows.badIff n).mp (haltImpliesBad hn even h)).2.2
  have no : ¬ ((n-3).Prime ∧ Nat.Prime 3) :=
    fun a => bad ⟨n-3,3,a.1,a.2,by omega⟩
  have skip : run fixed (input n) (Dual.dropTime (n-3) 3+1)=
      some (pair' (n-3-2) (3+2)) :=
    reject drift (by omega) (by decide) no
  have low := dropBound (n-3) 3
  obtain ⟨z,e,k⟩ := h
  by_contra! small
  rw [show Dual.dropTime (n-3) 3+1 = t+(1+(Dual.dropTime (n-3) 3-t)) by omega,
    run_add,e] at skip
  change run fixed z (1+(Dual.dropTime (n-3) 3-t))=some _ at skip
  rw [run_add] at skip
  change (step fixed z).bind _=some _ at skip
  rw [k] at skip
  contradiction

end TM17.Stride
#print axioms TM17.Stride.sameFirst
#print axioms TM17.Stride.successLive
#print axioms TM17.Stride.haltIff
#print axioms TM17.Stride.budget
