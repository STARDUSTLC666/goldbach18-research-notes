import FamilyTrace
/-! A transition-preserving map transfers a halt, including its exact time.
No assumption of injectivity or total reachability of the target states. -/
set_option autoImplicit false
namespace TM17.Long.Family
open Checked (haltUnique haltLowerBound)
variable {k l : ℕ} {M : Machine k} {N : Machine l} {f : Fin k → Fin l}

def enc (f : Fin k → Fin l) (x : Config k) : Config l := (f x.1,x.2)
def renameMove (f : Fin k → Fin l) (m : Move k) : Move l := (m.1,m.2.1,f m.2.2)
def Simulates (M : Machine k) (N : Machine l) (f : Fin k → Fin l) : Prop :=
  ∀ s b, act N (f s) b = (act M s b).map (renameMove f)

theorem Simulates.step_commutes (e : Simulates M N f) (x : Config k) :
    step N (enc f x) = (step M x).map (enc f) := by
  have a := e x.1 (x.2 0)
  unfold act at a
  unfold step enc
  dsimp only
  rw [a]
  cases h : if x.2 0 then (M x.1).2 else (M x.1).1 with
  | none => rfl
  | some v => obtain ⟨_,_,_⟩ := v; rfl

theorem Simulates.commutes (e : Simulates M N f) (x : Config k) (t : ℕ) :
    run N (enc f x) t = (run M x t).map (enc f) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (run N (enc f x) t).bind (step N)=((run M x t).bind (step M)).map (enc f)
    rw [ih]
    cases run M x t with
    | none => rfl
    | some y => exact e.step_commutes y

theorem Simulates.halt (e : Simulates M N f) {s : Fin k} {t : ℕ}
    (h : Rows.HaltAt M (blank s) t) : Rows.HaltAt N (blank (f s)) t := by
  obtain ⟨x,h,stop⟩ := h
  refine ⟨enc f x,?_,?_⟩
  · change run N (enc f (blank s)) t=some _
    rw [e.commutes,h]
    rfl
  · rw [e.step_commutes,stop]
    rfl

theorem transfer {M N : Machine 17} {f : Fin 17 → Fin 17} {t : ℕ}
    (e : Simulates M N f) (zero : f 0=0) (h : Reject M t) (early : t<18666048) :
    Reject N t := by
  have stop := e.halt ((h.1 t).mpr rfl)
  rw [zero] at stop
  exact ⟨fun _ => ⟨fun b => haltUnique b stop,fun he => he.symm ▸ stop⟩,
    fun spec => (Nat.not_lt_of_ge (haltLowerBound spec stop)) early⟩

end TM17.Long.Family
#print axioms TM17.Long.Family.Simulates.halt
#print axioms TM17.Long.Family.transfer
