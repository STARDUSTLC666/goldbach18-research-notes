import NextTrace
/-! Consecutive reads on the one-mark trajectory of the original
lettering of Next17. Each window starts at a proved reachable gate. -/
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 12000
namespace TM17.Next.History
open Touch
abbrev Slot := Fin 17 × Bool
def key (x : Config 17) : Slot := (x.1,x.2 0)
def op (p : Slot) : Move 17 := (act machine p.1 p.2).getD (false,false,0)
def dst (p : Slot) := (op p).2.2
def out (p : Slot) := ((op p).1,(op p).2.1)
def link (p : Slot) (b : Bool) : Slot := (dst p,b)

theorem lookup : ∀ p : Slot, act machine p.1 p.2=some (op p) := by
  rintro ⟨j,b⟩
  revert j b
  decide +kernel

/-- Read b after action p. The nine omitted cases are not needed here. -/
def seen (p : Slot) (b : Bool) : Bool :=
  if p=(8,false) then !b else
  b || !(p == (1,false) || p == (2,false) || p == (3,true) ||
    p == (4,false) || p == (4,true) || p == (12,false) ||
    p == (16,false) || p == (16,true))

/-- The gate number, step offset and a nonconstant tape witness. -/
def sample : Slot → Bool → Fin 3 × ℕ × ℤ
  | (0,false), false => (0,35,2)
  | (0,false), true => (0,15,3)
  | (0,true), false => (0,16,2)
  | (0,true), true => (0,37,-3)
  | (1,false), true => (0,9,-5)
  | (1,true), false => (0,8,-2)
  | (1,true), true => (0,7,-5)
  | (2,false), true => (2,195,11)
  | (2,true), false => (2,194,10)
  | (2,true), true => (2,107,-4)
  | (3,false), false => (0,39,-2)
  | (3,false), true => (0,0,-2)
  | (3,true), true => (2,0,2)
  | (4,false), true => (0,2,-2)
  | (4,true), true => (0,43,2)
  | (5,false), false => (1,50,-2)
  | (5,false), true => (0,51,2)
  | (5,true), false => (0,5,2)
  | (5,true), true => (0,52,-2)
  | (6,false), false => (0,31,2)
  | (6,false), true => (0,12,-2)
  | (6,true), false => (0,11,3)
  | (6,true), true => (1,17,3)
  | (7,false), false => (0,69,6)
  | (7,false), true => (0,32,2)
  | (7,true), false => (0,13,5)
  | (7,true), true => (0,22,2)
  | (8,false), false => (0,14,-2)
  | (8,true), false => (0,23,2)
  | (8,true), true => (0,3,2)
  | (9,false), false => (2,103,90)
  | (9,false), true => (2,104,89)
  | (9,true), false => (2,10,10)
  | (9,true), true => (2,105,-2)
  | (10,false), false => (1,29,-2)
  | (10,false), true => (0,17,-2)
  | (10,true), false => (0,38,-4)
  | (10,true), true => (1,364,2)
  | (11,false), false => (0,58,-2)
  | (11,false), true => (0,24,2)
  | (11,true), false => (1,49,-2)
  | (11,true), true => (0,4,2)
  | (12,false), true => (0,6,2)
  | (12,true), false => (0,20,2)
  | (12,true), true => (0,10,2)
  | (13,false), false => (1,30,-3)
  | (13,false), true => (1,35,-6)
  | (13,true), false => (0,18,-3)
  | (13,true), true => (1,75,-5)
  | (14,false), false => (0,40,2)
  | (14,false), true => (0,41,2)
  | (14,true), false => (0,1,4)
  | (14,true), true => (0,42,-2)
  | (15,false), false => (2,102,2)
  | (15,false), true => (2,9,2)
  | (15,true), false => (2,8,10)
  | (15,true), true => (2,1,3)
  | (16,false), true => (2,11,2)
  | (16,true), true => (2,106,-3)
  | _, _ => (0,0,0)

def triple (x y z : Tape 17) (p : Slot) (b : Bool) (i : ℤ) : Bool :=
  decide (key (view x)=p ∧ y.here=b ∧ ¬flag (view x) ∧ ¬flag (view y) ∧ ¬flag (view z))
    && witnessAt y i

def check (p : Slot) (b : Bool) : Bool :=
  let w := sample p b
  match iterate machine (window w.1) w.2.1 with
  | none => false
  | some x =>
    match finiteStep machine x with
    | none => false
    | some y =>
      match finiteStep machine y with
      | none => false
      | some z => triple x y z p b w.2.2

theorem checked : ∀ p b, seen p b=true → check p b=true := by
  rintro ⟨j,b⟩
  revert j b
  decide +kernel

theorem visits {p : Slot} {b : Bool} (hb : seen p b=true) :
    ∃ t x y z, run machine initial t=some x ∧ step machine x=some y ∧
      step machine y=some z ∧ key x=p ∧ y.2 0=b ∧
      ¬flag x ∧ ¬flag y ∧ ¬flag z ∧ Uneven y.2 := by
  obtain ⟨a,h⟩ := windows (c:=initial) ⟨_,boot⟩ (sample p b).1
  have q := checked p b hb
  unfold check at q
  dsimp only at q
  cases u : iterate machine (window (sample p b).1) (sample p b).2.1 with
  | none => rw [u] at q; contradiction
  | some x =>
    rw [u] at q
    dsimp only at q
    cases v : finiteStep machine x with
    | none => rw [v] at q; contradiction
    | some y =>
      rw [v] at q
      dsimp only at q
      cases w : finiteStep machine y with
      | none => rw [w] at q; contradiction
      | some z =>
        rw [w] at q
        obtain ⟨i,j⟩ := Bool.and_eq_true_iff.mp q
        obtain ⟨e,d,nx,ny,nz⟩ := of_decide_eq_true i
        refine ⟨a+(sample p b).2.1,view x,view y,view z,?_,?_,?_,e,d,nx,ny,nz,
          (sample p b).2.2,of_decide_eq_true j⟩
        · rw [run_add,h]
          exact iterate_sound u
        · exact iterate_sound (show Go machine 1 x y from v)
        exact iterate_sound (show Go machine 1 y z from w)

end TM17.Next.History
#print axioms TM17.Next.History.checked
#print axioms TM17.Next.History.visits
