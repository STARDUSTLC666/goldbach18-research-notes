import HalfTape
/-! A sharp state bound for conversion with a left delimiter.
The lower bound only uses two input sizes and two output cells. -/
set_option autoImplicit false
namespace TM103.Half
open ZeroStart TM16.Nine TM16.Port
variable {σ : Type} {P : Rules σ} {q : Labels σ} {c : Code}

def Target (P : Rules σ) (z : Zipper σ) (s : σ) (n t : ℕ) : Prop :=
  let y := view (σ:=σ) ⟨s,[false,false,true],false::emit n []⟩
  iter (step P) (view z) t = some y ∧ step P y = none

def Converts (P : Rules σ) (q : Labels σ) (c : Code) : Prop :=
  Bare P q c ∧ ∀ n : ℕ, ∃ s t, Target P (probe q c (n+2) [] []) s n t

theorem achieved : Converts binary mark tint := by
  refine ⟨retained,fun n => ⟨2,duration n,?_,rfl⟩⟩
  rw [←entry]
  have e : view (input n [false,false,false] []) = init n := by
    have h := erase (0:U) (List.replicate (n+1) true) [false] 3
    simpa [init,input,pad,List.replicate_succ] using h
  rw [e]
  exact data n

theorem recover {z : Zipper σ} {s : σ} {n t : ℕ} (h : Target P z s n t) :
    Stops (tick P) z t := by
  obtain ⟨g,b⟩ := h
  rw [carry] at g
  cases e : iter (tick P) z t with
  | none => simp [e] at g
  | some y =>
    rw [e,Option.map_some] at g
    rw [←Option.some.inj g,one] at b
    exact ⟨y,e,by simpa using b⟩

theorem forbidden {z y : Zipper σ} {s : σ} {n t u : ℕ}
    (h : Target P z s n t) (a : Go P u z y)
    (same : y.back.getD 1 false = y.back.getD 2 false) : ¬ Stops (tick P) z u := by
  intro halt
  have et : u=t := by
    obtain ⟨_,d,_⟩ := recover h
    exact Nat.le_antisymm (stop_split a (recover h)).1 (stop_split d halt).1
  subst u
  have e := h.1
  unfold Go at a
  rw [carry,a,Option.map_some] at e
  have d := Option.some.inj e
  have bad : (view y).2 (-2) = (view y).2 (-3) := same
  rw [d] at bad
  exact Bool.false_ne_true bad

theorem necessary [Fintype σ] (h : Converts P q c) : 11 ≤ Fintype.card σ := by
  obtain ⟨s,t,e⟩ := h.2 4
  obtain ⟨s',t',o'⟩ := h.2 5
  exact escapeRank h.1 3 3 (by decide) (by decide) [] [] [] []
    (forbidden e (evenTime h.1 3 (by decide) [] []) rfl)
    (forbidden o' (oddTime h.1 3 (by decide) [] []) rfl) 6 t [] [] (recover e)

def feasible (k : ℕ) : Prop :=
  ∃ (P : Rules (Fin k)) (q : Labels (Fin k)) (c : Code), Converts P q c

theorem minimum : IsLeast {k : ℕ | feasible k} 11 := by
  refine ⟨⟨binary,mark,tint,achieved⟩,?_⟩
  rintro k ⟨P,q,c,h⟩
  simpa using necessary h

end TM103.Half
#print axioms TM103.Half.minimum
