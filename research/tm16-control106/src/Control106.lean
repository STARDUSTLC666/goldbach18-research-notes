import Schedule106
/-! Absolute coordinates. The observed information at time i is q i
and, at the very end, that the command is undefined. Neither the head
motion nor a single tape bit is specified by Control. -/
set_option autoImplicit false
set_option maxHeartbeats 7000000
namespace R106
abbrev Q := Fin 16
abbrev Tape := ℤ → Bool
abbrev Action := Option (Bool × Bool × Q)
abbrev Machine := Q → Bool → Action
def idx (i : ℕ) : Q := ⟨i%16,Nat.mod_lt _ (by decide)⟩
def q (i : ℕ) : Q := idx (state i)
def result (a : Action) := match a with | none => 0 | some (_,_,s) => s.val+1
def wr (a : Action) := match a with | none => false | some (b,_,_) => b
def mv (a : Action) := match a with | none => false | some (_,d,_) => d

structure Control (m : Machine) where
  pos : ℕ → ℤ
  tape : ℕ → Tape
  origin : pos 0=0
  moves : ∀ i, i<1433 → ∃ b d, m (q i) (tape i (pos i))=some (b,d,q (i+1)) ∧
    pos (i+1)=pos i+sign d ∧ ∀ z, tape (i+1) z=if z=pos i then b else tape i z
  stop : m (q 1433) (tape 1433 (pos 1433))=none

def Fits (m : Machine) (u : Log) :=
  ∀ j, j<32 →
    let a := m (idx (j/2)) (u.color (j/2) ^^ (j%2==1))
    result a=target j ∧ wr a=u.put j ∧ mv a=u.dir j

namespace Control
variable {m : Machine} (t : Control m)
def rd (i : ℕ) := t.tape i (t.pos i)
def paint (s : ℕ) := t.rd (first (2*s))
def slot (j : ℕ) := m (idx (j/2)) (t.paint (j/2) ^^ (j%2==1))

theorem act (i : ℕ) (h : i≤1433) : result (m (q i) (t.rd i))=target (edge i) := by
  unfold rd
  by_cases e : i=1433
  · subst i
    rw [t.stop,endID.1,endID.2.1];rfl
  obtain ⟨w,d,a,_⟩ := t.moves i (by omega)
  rw [a]
  have g : target (edge i)=state (i+1)+1 := (places ⟨i,by omega⟩).1
  rw [g]
  simp [result,q,idx,Nat.mod_eq_of_lt (stateLt (i+1))]

theorem two (s : ℕ) (l : s<16) (b : ℕ) (c : b≤1) :
    result (m (idx s) (t.rd (first (2*s+b))))=target (2*s+b) := by
  have a : 2*s+b<32 := by omega
  obtain ⟨p,r⟩ : first (2*s+b)≤1433 ∧ edge (first (2*s+b))=2*s+b := every ⟨_,a⟩
  have u := t.act _ p
  rw [q,state,r,show (2*s+b)/2=s by omega] at u
  exact u

theorem forced (j : ℕ) (l : j<32) (b : Bool)
    (a : result (m (idx (j/2)) b)=target j) : b=(t.paint (j/2) ^^ (j%2==1)) := by
  let s := j/2
  have h : s<16 := by unfold s;omega
  have g := t.two s h 0 (by decide)
  simp only [Nat.add_zero] at g
  have r := t.two s h 1 (by decide)
  have v : target (2*s)≠target (2*s+1) := separate ⟨s,h⟩
  have ne : t.paint s≠t.rd (first (2*s+1)) := by
    intro e
    unfold paint at e
    rw [e,r] at g
    exact v g.symm
  change result (m (idx s) b)=target j at a
  change b=(t.paint s ^^ (j%2==1))
  by_cases odd : j%2=1
  · have z : b≠t.paint s := by
      intro e
      rw [e,paint,g] at a
      exact v (a.trans (congrArg target (show j=2*s+1 by unfold s;omega)))
    rw [odd]
    revert z
    cases b <;> cases t.paint s <;> decide
  · have z : b≠t.rd (first (2*s+1)) := by
      intro e
      rw [e,r] at a
      exact v ((congrArg target (show 2*s=j by unfold s;omega)).trans a.symm)
    rw [show j%2=0 by omega]
    revert z ne
    cases b <;> cases t.paint s <;> cases t.rd (first (2*s+1)) <;> decide

theorem readEq (i : ℕ) (l : i≤1433) :
    t.rd i=(t.paint (state i) ^^ (edge i%2==1)) :=
  t.forced _ (small i) _ (t.act i l)

theorem moveEq (i : ℕ) (l : i<1433) :
    ∃ b d, t.slot (edge i)=some (b,d,q (i+1)) ∧
    t.pos (i+1)=t.pos i+sign d ∧ ∀ z, t.tape (i+1) z=if z=t.pos i then b else t.tape i z := by
  have a : t.slot (edge i)=m (q i) (t.rd i) := by rw [t.readEq i (by omega)];rfl
  rw [a]
  exact t.moves _ l

def log : Log where
  pos := t.pos
  tape := t.tape
  dir := fun j => mv (t.slot j)
  color := t.paint
  put := fun j => wr (t.slot j)
  origin := t.origin
  step := by
    intro i l
    obtain ⟨w,d,a,p,_⟩ := t.moveEq i l
    rw [a];exact p
  update := by
    intro i l z
    obtain ⟨w,d,a,_,p⟩ := t.moveEq i l
    rw [a];exact p z
  seen := t.readEq

theorem fits : Fits m t.log := by
  intro j l
  refine ⟨?_,rfl,rfl⟩
  obtain ⟨a,b⟩ : first j≤1433 ∧ edge (first j)=j := every ⟨j,l⟩
  have f := t.act _ a
  rw [q,state,b] at f
  have g := t.forced j l _ f
  rw [g] at f
  exact f
end Control
end R106
#print axioms R106.Control.fits
