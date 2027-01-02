import MapRank
import MapWalk
/-! The hidden read bit differs by a state-dependent polarity. A write
followed by a later read propagates the polarity across roles. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace QuickMap
open ZeroStart QuickStream
variable (c : Case)
def paint (q : Fin 16) := input c q false
def color (q : Fin 16) (b : Bool) := written c q b ^^ (table q b).1

theorem readWrite (i : ℕ) (h : i<186) :
    paint c (state i) = (c.bit (prev i) ^^ rd i) ∧
    color c (state i) (rd i) = (c.bit i ^^ ink i) := by
  obtain ⟨a,e⟩ := onto c (state i) (c.bit (prev i))
  have s := used c (state i) a
  rw [←e] at s
  have g := c.steps i h
  change c.machine (c.f (state i)) (c.bit (prev i)) =
    some (c.bit i,direction i,c.f (state (i+1))) at g
  rw [g,Option.some.injEq,Prod.mk.injEq,Prod.mk.injEq] at s
  have v : table (state i) (rd i)=(ink i,direction i,state (i+1)) := (position.2.2 ⟨i,h⟩).2
  have eq : (table (state i) (rd i)).2.2=(table (state i) a).2.2 := by
    rw [v];exact injective c s.2.2
  have r : a=rd i := by
    cases a <;> cases d : rd i
    · rfl
    · rw [d] at eq
      exact (different _ eq.symm).elim
    · rw [d] at eq
      exact (different _ eq).elim
    · rfl
  subst a
  constructor
  · rw [e,recode]
    unfold paint
    cases rd i <;> cases input c (state i) false <;> rfl
  · unfold color
    rw [v,s.1]

theorem connect (i j : ℕ) (h : decide (i<186 ∧ j < i ∧ prev i=j)=true) :
    paint c (state i) = color c (state j) (rd j) := by
  obtain ⟨hi,lt,e⟩ := of_decide_eq_true h
  have a := (historyOK ⟨i,hi⟩).1
  change (prev i=186+i ∧ rd i=false) ∨ (prev i < i ∧ pos (prev i)=pos i ∧ rd i=ink (prev i)) at a
  rcases a with k|k
  · omega
  rw [(readWrite c i hi).1,(readWrite c j (by omega)).2,k.2.2,e]

def pAt (n : ℕ) : Bool := if n<16 then paint c (label n)
  else color c (label ((n-16)/2)) ((n-16)%2 == 1)

theorem forward (i j a b : ℕ) (h : decide (i<186 ∧ j < i ∧ prev i=j)=true)
    (e : pAt c a=paint c (state i))
    (f : pAt c b=color c (state j) (rd j)) : pAt c a=pAt c b :=
  e.trans ((connect c i j h).trans f.symm)

def which (n : ℕ) : ℕ :=
  if n=42 then 42 else if n=1 ∨ n=11 ∨ n=28 ∨ n=30 ∨ n=31 then 1 else 0

end QuickMap
#print axioms QuickMap.connect
