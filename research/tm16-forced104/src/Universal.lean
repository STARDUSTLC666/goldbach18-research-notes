import Four
import Script
/-! No choice of values for the three interspersed words can avoid
the obstruction. The edit cost allows arbitrary insertions and deletions. -/
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
namespace Cut104
open ZeroStart

theorem atLeastFour {n : ℕ} {d : ℕ} {w : Word} (le : n ≤ 16) (m : Machine n)
    (part : hole m) (e : Edits d whole w) (a : occurs m w) : 4 ≤ d :=
  arbitraryGaps le m part gap0 gap1 gap2 e a

/-- A slot must be read at some point, not merely defined. -/
def Uses (m : Machine 16) (q : Fin 16) (b : Bool) (s : Fin 16) (x : ℤ → Bool) :
    Word → Prop
  | [] => False
  | a::w => (s=q ∧ x 0=b) ∨
      ∃ u, m s (x 0)=some (a.1,a.2,u) ∧ Uses m q b u (shift x a.1 a.2) w

def remove (m : Machine 16) (q : Fin 16) (b : Bool) : Machine 16 := fun s c =>
  if s=q ∧ c=b then none else m s c

theorem replay {m : Machine 16} {s : Fin 16} {x : ℤ → Bool} {w : Word}
    (g : plays m s x w) (q : Fin 16) (b : Bool) :
    Uses m q b s x w ∨ plays (remove m q b) s x w := by
  induction w generalizing x s with
  | nil => exact Or.inr True.intro
  | cons a w ih =>
    rw [plays] at g
    obtain ⟨u,e,f⟩ := g
    rw [Uses,plays]
    by_cases d : s=q ∧ x 0=b
    · exact Or.inl (Or.inl d)
    rcases ih f with used|ok
    · exact Or.inl (Or.inr ⟨u,e,used⟩)
    · exact Or.inr ⟨u,by rw [remove,ite_eq_right d,e],ok⟩

theorem all32 {z : Sample} (force : TotalForces z) (m : Machine 16)
    (s : Fin 16) (x : ℤ → Bool) (h : Emits z m s x) :
    ∀ q b, Uses m q b s x (moves z) := by
  intro q b
  have a : plays m s x (moves z) := (corresponds z m s x 16 z.size).mpr h
  rcases replay a q b with ok|again
  · exact ok
  exact False.elim (total force (remove m q b) ⟨s,x,again⟩ ⟨q,b,by simp [remove]⟩)

theorem allFour {z : Sample} (a : z=t00 ∨ z=t10 ∨ z=t20 ∨ z=t30)
    (m : Machine 16) (s : Fin 16) (x : ℤ → Bool) (h : Emits z m s x) :
    ∀ q b, Uses m q b s x (moves z) := by
  obtain ⟨⟨_,A⟩,⟨_,B⟩,⟨_,C⟩,⟨_,D⟩⟩ := four
  apply all32 _ m s x h
  rcases a with rfl|rfl|rfl|rfl
  · exact A
  · exact B
  · exact C
  · exact D

end Cut104
#print axioms Cut104.atLeastFour
#print axioms Cut104.allFour
