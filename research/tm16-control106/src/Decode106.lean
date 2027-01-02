import Colors106
import Control106
import Sweep106
/-! For either normal motion, all instructions are determined by
two independent polarities and the choice of reflection. -/
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace R106

def slotAt (s : Q) (b a c : Bool) := 2*s.val+(b ^^ color a c s.val).toNat
def emit (j : ℕ) (w d : Bool) : Action :=
  if target j=0 then none else some (w,d,idx (target j-1))
def model (a c : Bool) (m : ℕ) : Machine := fun s b =>
  let j := slotAt s b a c
  emit j (put a c j) (bit m j)

theorem extAction {p : Action} {j : ℕ} {w d : Bool} (t : result p=target j)
    (g : target j≠0 → wr p=w ∧ mv p=d) : p=emit j w d := by
  cases p with
  | none => simp only [emit,←t,result,ite_true]
  | some x =>
    obtain ⟨b,l,s⟩ := x
    have a : target j=s.val+1 := t.symm
    have e := g (by omega)
    change b=w ∧ l=d at e
    simp [emit,a,e.1,e.2,idx,Nat.mod_eq_of_lt s.isLt]

theorem invert (s : Q) (i a b : Bool) (j : ℕ) (e : j=slotAt s i a b) :
    j<32 ∧ j/2=s.val ∧ (color a b (j/2) ^^ (j%2==1))=i := by
  subst j
  unfold slotAt
  generalize h : color a b s.val = c
  have v : (2*s.val+(i ^^ c).toNat)/2=s.val := by
    have : (i ^^ c).toNat≤1 := by cases i <;> cases c <;> decide
    omega
  rw [v,h]
  have l := s.isLt
  cases i <;> cases c <;> simp <;> omega

theorem decode {p : Machine} {u : Log} (fits : Fits p u) (h : Normal u) {m : ℕ}
    (g : Agrees u full m) : p=model (u.color 0) (u.color 1) m := by
  funext s b
  let j := slotAt s b (u.color 0) (u.color 1)
  have ⟨l,e,a⟩ := invert s b (u.color 0) (u.color 1) j rfl
  have k := fits j l
  have r : idx (j/2)=s := by rw [e];exact Fin.ext (Nat.mod_eq_of_lt s.isLt)
  have t : (u.color (j/2) ^^ (j%2==1))=b := by rw [palette h _ (by omega),a]
  change result (p _ _)=_ ∧ wr (p _ _)=_ ∧ mv (p _ _)=_ at k
  rw [r,t] at k
  change p s b=emit j _ _
  apply extAction k.1
  intro pos
  have ne : j≠26 := fun w => pos (w.symm ▸ endID.2.1)
  have on : bit full j=true := by
    have all : ∀ i : Fin 32, i.val≠26 → bit full i.val=true := by decide +kernel
    exact all ⟨j,l⟩ ne
  exact ⟨k.2.1.trans (output h j l ne),k.2.2.trans (g j l on)⟩

theorem eight {p : Machine} (t : Control p) (few : ¬Many (t.tape 0) 456) :
    ∃ a b, p=model a b right ∨ p=model a b left := by
  have h := sparse t.log few
  refine ⟨t.log.color 0,t.log.color 1,?_⟩
  rcases h with g|g
  · exact Or.inl (decode t.fits (.inl g) g)
  · exact Or.inr (decode t.fits (.inr g) g)
end R106
#print axioms R106.eight
