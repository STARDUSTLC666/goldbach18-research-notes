import PhaseRows
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
/-! Unbounded blank-tape exclusion of 15 starting labels, regardless
of how the five free transitions are filled. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace TM17.Phase.Boot
def drift (x : Tape 17) : Prop :=
  x.here=false ∧ ((x.right=[] ∧ (x.s=0 ∨ x.s=5 ∨ x.s=11 ∨ x.s=13)) ∨
    (x.left=[] ∧ (x.s=6 ∨ x.s=7 ∨ x.s=14)))
instance (x : Tape 17) : Decidable (drift x) := by unfold drift;infer_instance

def dummy : Free := ⟨(none,none),none,(none,none)⟩
def atTime (s : Fin 17) (t : ℕ) :=
  (iterate (table dummy) (vacant s) t).getD (vacant s)
def missing (x : Config 17) := x.1≠1 ∨ x.2 1=false
instance (x : Config 17) : Decidable (missing x) := by unfold missing;infer_instance

theorem usual : ∀ s, s≠2 → s≠15 → ∀ i : Fin 5,
    missing (view (atTime s i.val)) ∧ (i.val=4 → drift (atTime s i.val)) := by decide +kernel

theorem early (f : Free) (s : Fin 17) (a : s≠2) (b : s≠15) (i : Fin 5) :
    Go (table f) i.val (vacant s) (atTime s i.val) := by
  fin_cases s <;> first | exact (a rfl).elim | exact (b rfl).elim | fin_cases i <;> rfl

theorem stepDrift (f : Free) {x : Tape 17} (h : drift x) :
    ∃ y, Go (table f) 1 x y ∧ drift y := by
  rcases x with ⟨s,l,b,r⟩
  simp only [drift] at h
  rcases h with ⟨rfl,⟨rfl,h⟩|⟨rfl,h⟩⟩
  · rcases h with rfl|rfl|rfl|rfl
    · exact ⟨R 0 (true::l) [],rfl,rfl,.inl ⟨rfl,.inl rfl⟩⟩
    · exact ⟨R 5 (false::l) [],rfl,rfl,.inl ⟨rfl,.inr (.inl rfl)⟩⟩
    · exact ⟨R 11 (false::l) [],rfl,rfl,.inl ⟨rfl,.inr (.inr (.inl rfl))⟩⟩
    · exact ⟨R 13 (false::l) [],rfl,rfl,.inl ⟨rfl,.inr (.inr (.inr rfl))⟩⟩
  rcases h with rfl|rfl|rfl
  · exact ⟨L 6 [] (false::r),rfl,rfl,.inr ⟨rfl,.inl rfl⟩⟩
  · exact ⟨L 7 [] (false::r),rfl,rfl,.inr ⟨rfl,.inr (.inl rfl)⟩⟩
  exact ⟨L 14 [] (true::r),rfl,rfl,.inr ⟨rfl,.inr (.inr rfl)⟩⟩

theorem blankRun (f : Free) (s : Fin 17) (a : s≠2) (b : s≠15) (t : ℕ) :
    ∃ z, run (table f) (blank s) t=some z ∧ missing z := by
  rw [←view_vacant]
  by_cases lt : t<5
  · exact ⟨_,iterate_sound (early f s a b ⟨t,lt⟩),(usual s a b ⟨t,lt⟩).1⟩
  have beyond (i : ℕ) : ∃ z, Go (table f) (4+i) (vacant s) z ∧ drift z := by
    induction i with
    | zero => exact ⟨_,early f s a b 4,(usual s a b 4).2 rfl⟩
    | succ i ih =>
      obtain ⟨z,r,h⟩ := ih
      obtain ⟨w,g,d⟩ := stepDrift f h
      exact ⟨w,r.plus g,d⟩
  obtain ⟨z,g,h⟩ := beyond (t-4)
  refine ⟨_,iterate_sound (g.time (show 4+(t-4)=t by omega)),.inl ?_⟩
  change z.s ≠ 1
  rcases h.2 with ⟨_,w⟩|⟨_,w⟩ <;> omega

theorem need {f : Free} {s : Fin 17} {p q t : ℕ} {l r : Bits}
    (h : run (table f) (blank s) t=some (view (point p q l r))) : s=2 ∨ s=15 := by
  by_contra! a
  obtain ⟨z,g,d⟩ := blankRun f s a.left a.right t
  rw [h] at g
  rw [←Option.some.inj g] at d
  exact d.elim (fun e => e rfl) (fun e => Bool.noConfusion (show true=false from e))

theorem needForHalt {f : Free} {s : Fin 17} {t : ℕ} {z : Config 17}
    (h : run (table f) (blank s) t=some z) (stop : step (table f) z=none) :
    s=2 ∨ s=15 := by
  by_contra! a
  obtain ⟨_,g,_⟩ := blankRun f s a.left a.right (t+1)
  change (run _ _ t).bind _ = _ at g
  rw [h,Option.bind_some,stop] at g
  contradiction
end TM17.Phase.Boot
#print axioms TM17.Phase.Boot.need
#print axioms TM17.Phase.Boot.needForHalt
