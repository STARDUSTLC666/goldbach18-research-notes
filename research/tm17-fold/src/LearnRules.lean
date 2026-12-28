import Recording
import Mathlib.Data.Fintype.EquivFin
/-! Inferring a deterministic controller from a finite write-and-move sequence.
No state numbers or scanned symbols are part of the observation. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace TM17.Fold.Data

def anchor (a : Fin 17) : ℕ :=
  match a.val with
  | 0 => 204 | 1 => 194 | 2 => 18 | 3 => 1024 | 4 => 17 | 5 => 159
  | 6 => 23 | 7 => 24 | 8 => 188 | 9 => 52 | 10 => 146 | 11 => 189
  | 12 => 193 | 13 => 147 | 14 => 1535 | 15 => 43 | _ => 4

variable {k : ℕ} {M : Machine k} {f : ℕ → Fin k} {i j : ℕ}
def equalInput (i j : ℕ) : Bool := decide (i<1541 ∧ j<1541 ∧ rd i=rd j)
def out (i : ℕ) := (wr i,rt i)

def reject (i j : ℕ) : ℕ → Bool
  | 0 => false
  | d+1 => equalInput i j && (decide (out i ≠ out j) || reject (i+1) (j+1) d)

theorem deterministic (p : Plays M f) (a : equalInput i j=true) (e : f i=f j) :
    out i=out j ∧ f (i+1)=f (j+1) := by
  obtain ⟨li,lj,h⟩ := of_decide_eq_true a
  have s := p i li
  rw [e,h,p j lj] at s
  obtain ⟨w,g⟩ := Prod.mk.inj (Option.some.inj s)
  obtain ⟨d,x⟩ := Prod.mk.inj g
  exact ⟨Prod.ext w.symm d.symm,x.symm⟩

theorem forward (p : Plays M f) (i j : ℕ) (a : equalInput i j=true) (e : f i=f j) :
    f (i+1)=f (j+1) := (deterministic p a e).2

theorem rejected (p : Plays M f) {d : ℕ} (g : reject i j d=true) : f i≠f j := by
  induction d generalizing i j with
  | zero => contradiction
  | succ d ih =>
    rw [reject] at g
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp g
    intro e
    obtain ⟨v,r⟩ := deterministic p a e
    rcases Bool.or_eq_true_iff.mp b with h|h
    · exact of_decide_eq_true h v
    · exact ih h r

theorem clash (p : Plays M f) (i j : ℕ) (g : reject i j 6=true) : f i≠f j :=
  rejected p g

theorem apart (p : Plays M f) (i j : ℕ) (a : equalInput i j=true)
    (u : f (i+1)≠f (j+1)) : f i≠f j := fun e => u (forward p i j a e)

theorem bridge {i j u v : ℕ} (a : f i=f u) (b : f j=f v) (g : f u≠f v) : f i≠f j :=
  fun e => g (a.symm.trans (e.trans b))

theorem independent (p : Plays M f) : Function.Injective (fun a => f (anchor a)) := by
  have test : ∀ i j : Fin 17, i ≠ j → reject (anchor i) (anchor j) 6=true := by decide +kernel
  intro a b e
  by_contra ne
  exact rejected p (test a b ne) e

theorem lower {s : Fin k} (h : Records M s) : 17≤k := by
  obtain ⟨_,_,p⟩ := recover h
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ (independent p)

theorem easy (p : Plays M f) (small : k≤17) (x a : ℕ)
    (test : ∀ b : Fin 17, anchor b=a ∨ reject x (anchor b) 6=true) :
    f x=f a := by
  have le : 17≤k := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ (independent p)
  have bij := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨independent p,by rw [Fintype.card_fin,Fintype.card_fin];omega⟩
  obtain ⟨b,h⟩ := bij.2 (f x)
  rcases test b with e|e
  · exact h.symm.trans (congrArg f e)
  exact (rejected p e h.symm).elim

end TM17.Fold.Data
#print axioms TM17.Fold.Data.lower
#print axioms TM17.Fold.Data.independent

