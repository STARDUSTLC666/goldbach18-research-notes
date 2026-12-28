import PatchOnes60
/-! Completion of a partial read table. 0 encodes the missing action,
and codes 1..72 encode one written bit, a direction and the next state.
A0 is kept undefined when counting labelled completions. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000
namespace Goldbach18.Masks61
open Finset Cross49 Patch60

abbrev Slot := Fin 36
abbrev Digit := Fin 73
abbrev Word := Slot → Digit
abbrev Pattern := List ℕ × ℕ

def index (s : Fin 18) (b : Bool) : Slot := ⟨2*s.val+b.toNat,by cases b <;> simp <;> omega⟩
def machine (w : Word) : Machine 18 := fun s =>
  (decode (w (index s false)).val,decode (w (index s true)).val)
def mask (p : Pattern) : Word := fun i =>
  if i.val=0 then 0 else ⟨p.1[i.val]?.getD 0 % 73,by omega⟩
def trial (p : Pattern) :=
  check (machine (mask p)) 14 0 (.meet 2 25 p.2 27 2 0)

def pick (p : Pattern) (i : Slot) : Finset Digit :=
  if i.val=0 ∨ mask p i ≠ 0 then {mask p i} else univ
def family (p : Pattern) : Finset Word := Fintype.piFinset (pick p)

variable {p q : Pattern} {w : Word}
lemma access (h : w ∈ family p) (i : Slot) (d : i.val=0 ∨ mask p i ≠ 0) :
    w i=mask p i := by
  have a := Fintype.mem_piFinset.mp h i
  simpa only [pick,ite_eq_left d,mem_singleton] using a

theorem halt (h : w ∈ family p) : act (machine w) 0 false = none := by
  have a := access h (index 0 false) (.inl rfl)
  change decode (w (index 0 false)).val=none
  rw [a]
  rfl

theorem extendsMask (h : w ∈ family p) :
    Extends (machine (mask p)) (machine w) id := by
  intro s b v d t a
  have ar (x : Word) : act (machine x) s b=decode (x (index s b)).val := by cases b <;> rfl
  have ne : mask p (index s b) ≠ 0 := by
    intro eq
    rw [ar,eq] at a
    contradiction
  change act (machine w) s b=some (v,d,t)
  rw [ar,access h _ (.inr ne),← ar]
  exact a

theorem invalid (h : w ∈ family p) (cert : trial p=true) (z : Fin 18) :
    ¬Valid (machine w) 14 z :=
  (extendsMask h).excluded (o:=14) (p:=2) (q:=25) (n:=p.2) (a:=27) (b:=2) (m:=0) cert

lemma leftInv (x : Digit) : encode (decode x.val)=x.val := by
  fin_cases x <;> decide +kernel

theorem faithful : Function.Injective machine := by
  intro x y e
  funext i
  have pos : i.val/2 < 18 := by omega
  let s : Fin 18 := ⟨i.val/2,pos⟩
  let b := decide (i.val%2=1)
  have eq : i = index s b := by
    ext
    simp only [index,s,b]
    by_cases a : i.val%2=1 <;> simp [a] <;> omega
  rw [eq]
  have xeq (u : Word) : act (machine u) s b=decode (u (index s b)).val := by cases b <;> rfl
  apply Fin.ext
  rw [← leftInv (x _),← leftInv (y _),← xeq,← xeq,e]

end Goldbach18.Masks61
#print axioms Goldbach18.Masks61.halt
#print axioms Goldbach18.Masks61.invalid
#print axioms Goldbach18.Masks61.faithful
