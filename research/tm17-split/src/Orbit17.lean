import SplitLine
import Guard17
/-! Certificates for arbitrary reuse of O0. -/
set_option autoImplicit false
namespace TM17.Split.Orbit
open TM17.Guard

/-- State J on an all-zero ray is an infinite right sweep. -/
def ray (z : Config 17) : Prop := z.1=9 ∧ ∀ i : ℤ, 0≤i → z.2 i=false

theorem nextRay {z v : Config 17} (h : ray z) (e : step (table none) z=some v) : ray v := by
  unfold step at e
  rw [h.1,h.2 0 (by decide)] at e
  change some ((9:Fin 17), fun i : ℤ => if i+1=0 then false else z.2 (i+1))=some v at e
  cases e
  refine ⟨rfl,?_⟩
  intro i hi
  change (if i+1=0 then false else z.2 (i+1))=false
  rw [h.2 (i+1) (by omega)]
  split <;> rfl

def src : Tape 17 := signalZ 7 5 (zero 6 []) (zero 9 [])
theorem srcView : view src = signal 7 5 :=
  viewSignal 7 5 (allZero_zero 6 allZero_nil) (allZero_zero 9 allZero_nil)

def target : Config 17 := signal 11 3
def Safe (o : Hole) (c : Config 17) : Prop :=
  ∀ i, run (table o) c i ≠ some target

abbrev Segment (o : Hole) := Cert (table o) target

variable {x y : Tape 17} {n : ℕ} {o : Hole}

theorem quiet (o : Hole) (g : Go (table none) n x y) : Segment o n x y := by
  have h := iterate_sound g
  exact ⟨(independence o h le_rfl).trans h, fun _ lt e =>
    avoids o h lt e ⟨rfl,signalRead 11 3⟩⟩

theorem atom (h : Go (table o) 1 x y) (j : ℤ)
    (diff : (view x).2 j ≠ target.2 j) : Segment o 1 x y := by
  refine ⟨iterate_sound h,?_⟩
  intro t lt e
  rw [show t=0 by omega] at e
  exact diff (congrArg (fun c : Config 17 => c.2 j) (Option.some.inj e))

theorem ahead (a : Segment o n x y) (b : Safe o (view y)) : Safe o (view x) := by
  intro t e
  by_cases h : t<n
  · exact a.avoid t h e
  rw [show t=n+(t-n) by omega,run_add,a.dest] at e
  exact b _ e

theorem halted (stop : step (table o) (view x)=none)
    (ne : view x ≠ target) : Safe o (view x) :=
  Cert.never (n := 0) (x := x) ⟨rfl,fun _ e => (Nat.not_lt_zero _ e).elim⟩ stop ne

theorem drift (o : Hole) (hs : x.s=9) (hh : x.here=false) (hr : AllZero x.right) :
    Safe o (view x) := by
  have h0 : ray (view x) := by
    refine ⟨hs,?_⟩
    intro i hi
    cases i with
    | negSucc i => omega
    | ofNat i =>
      cases i with
      | zero => exact hh
      | succ i => exact hr i
  have all : ∀ t v, run (table o) (view x) t=some v → ray v := by
    intro t
    induction t with
    | zero =>
      intro v e
      change some (view x)=some v at e
      cases e
      exact h0
    | succ t ih =>
      intro v e
      change (run (table o) (view x) t).bind (step (table o))=some v at e
      obtain ⟨b,eb,ev⟩ := Option.bind_eq_some_iff.mp e
      apply nextRay (ih b eb)
      have eq : table none b.1 = table o b.1 := by rw [(ih b eb).1];rfl
      unfold step at ev ⊢
      rwa [eq]
  intro t e
  exact (by decide : (14:Fin 17)≠9) (all t _ e).1

theorem forever {P : Config 17 → Prop}
    (back : ∀ c, P c → ∃ a b t, view a = c ∧ 0<t ∧ Segment o t a b ∧ P (view b))
    {c : Config 17} (start : P c) : Safe o c := by
  intro i
  induction i using Nat.strong_induction_on generalizing c with
  | ind i ih =>
    obtain ⟨a,b,t,e,l,g,p⟩ := back c start
    rw [←e]
    by_cases early : i<t
    · exact g.avoid _ early
    rw [show i=t+(i-t) by omega,run_add,g.dest]
    exact ih (i-t) (by omega) p

end TM17.Split.Orbit
#print axioms TM17.Split.Orbit.forever
#print axioms TM17.Split.Orbit.quiet
#print axioms TM17.Split.Orbit.drift
