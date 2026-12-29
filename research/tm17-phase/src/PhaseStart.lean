import PhaseUnit
import PhaseBlank
/-! All four completions of the first three resets drift from every
blank starting state. This result concerns the actual infinite tapes. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace TM17.Phase.Four
open Boot

def sink (x : Tape 17) := x.here=false ∧ x.left=[] ∧ (x.s=2 ∨ x.s=15)
def ready (s : Bool) (x : Tape 17) :=
  drift x ∨ (sink x ∧ x.s=(if s then 15 else 2))
instance (s : Bool) (x : Tape 17) : Decidable (ready s x) := by
  unfold ready sink
  infer_instance

def fromZero (s d : Bool) (j : Fin 17) (t : ℕ) :=
  (iterate (table (fill s d)) (vacant j) t).getD (vacant j)

theorem earlyAll : ∀ s d j (i : Fin 5),
    Go (table (fill s d)) i.val (vacant j) (fromZero s d j i.val) ∧
    missing (view (fromZero s d j i.val)) ∧
    (i.val=4 → ready s (fromZero s d j i.val)) := by
  unfold Go
  decide +kernel

theorem remains (s d : Bool) {x : Tape 17} (h : ready s x) :
    ∃ y, Go (table (fill s d)) 1 x y ∧ ready s y := by
  rcases h with h|⟨⟨a,b,_⟩,e⟩
  · obtain ⟨y,g,h⟩ := stepDrift (fill s d) h
    exact ⟨y,g,.inl h⟩
  rcases x with ⟨j,l,u,r⟩
  change u=false at a
  change l=[] at b
  change j=_ at e
  subst u l j
  cases s
  · exact ⟨L 2 [] (true::r),rfl,.inr ⟨⟨rfl,rfl,.inl rfl⟩,rfl⟩⟩
  exact ⟨L 15 [] (true::r),rfl,.inr ⟨⟨rfl,rfl,.inr rfl⟩,rfl⟩⟩

theorem blankAll (s d : Bool) (j : Fin 17) (t : ℕ) :
    ∃ z, run (table (fill s d)) (blank j) t=some z ∧ missing z := by
  rw [←view_vacant]
  by_cases small : t<5
  · obtain ⟨g,h,_⟩ := earlyAll s d j ⟨t,small⟩
    exact ⟨_,iterate_sound g,h⟩
  have tailRun (i : ℕ) : ∃ z, Go (table (fill s d)) (4+i) (vacant j) z ∧ ready s z := by
    induction i with
    | zero =>
      obtain ⟨g,_,h⟩ := earlyAll s d j 4
      exact ⟨_,g,h rfl⟩
    | succ i ih =>
      obtain ⟨z,g,h⟩ := ih
      obtain ⟨y,w,u⟩ := remains s d h
      exact ⟨_,g.plus w,u⟩
  obtain ⟨z,g,h⟩ := tailRun (t-4)
  refine ⟨_,iterate_sound (g.time (show 4+(t-4)=t by omega)),.inl ?_⟩
  change z.s≠1
  rcases h with ⟨_,⟨_,e⟩|⟨_,e⟩⟩|⟨⟨_,_,e⟩,_⟩ <;> omega

end TM17.Phase.Four
#print axioms TM17.Phase.Four.blankAll
