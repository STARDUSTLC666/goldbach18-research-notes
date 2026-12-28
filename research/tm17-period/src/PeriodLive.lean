import PeriodTail
/-! The partial instruction O1 is not a halting test from the ordinary
entry state. An externally read alarm and a missing transition are different. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace TM17.Period

def Clean (x : Config 17) : Prop :=
  (x.1=2 → x.2 1=false) ∧ (x.1=14 → x.2 0=false)

def Valid (q : Fin 17) (a : Hole) : Prop :=
    match a with
    | none => False
    | some m => (m.2.2=2 → m.1=false ∧ m.2.1=false) ∧
                (m.2.2=14 → q=2 ∧ m.2.1=true)

instance (q : Fin 17) (a : Hole) : Decidable (Valid q a) := by
  cases a <;> unfold Valid <;> simp only <;> infer_instance

theorem classify (q : Fin 17) (b : Bool) (ready : q=14 → b=false) :
    Valid q (act machine q b) := by
  revert ready
  decide +revert

theorem liveStep {x : Config 17} (h : Clean x) : ∃ y, step machine x=some y ∧ Clean y := by
  have c := classify x.1 (x.2 0) h.2
  cases e : act machine x.1 (x.2 0) with
  | none => rw [e] at c;contradiction
  | some m =>
    rw [e] at c
    refine ⟨shift x m, by rw [stepView,e];rfl,?_,?_⟩
    · intro eq
      obtain ⟨wb,dir⟩ := c.1 eq
      simp [shift,wb,dir]
    · intro eq
      obtain ⟨src,dir⟩ := c.2 eq
      simp [shift,dir,h.1 src]

theorem forever {x : Config 17} (h : Clean x) (t : ℕ) :
    ∃ y, run machine x t=some y ∧ Clean y := by
  induction t with
  | zero => exact ⟨x,rfl,h⟩
  | succ t ih =>
    obtain ⟨z,hz,c⟩ := ih
    obtain ⟨w,hw,cw⟩ := liveStep c
    refine ⟨w,?_,cw⟩
    change (run machine x t).bind _=some w
    rw [hz]; exact hw

theorem liveEntry {x : Config 17} (h : x.1=1) (t : ℕ) :
    run machine x t≠none := by
  obtain ⟨_,r,_⟩ := forever (x:=x) (by simp [Clean,h]) t
  rw [r];simp

theorem liveStream (n t : ℕ) : run machine (stream n) t≠none := liveEntry rfl t

theorem blankLoop (t : ℕ) : run machine (blank 1) t=some (blank 1) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (run machine (blank 1) t).bind _=some (blank 1)
    rw [ih]
    change some (shift (blank 1) (false,true,1))=some (blank 1)
    simp [shift,blank]

end TM17.Period
#print axioms TM17.Period.liveEntry
#print axioms TM17.Period.liveStream
#print axioms TM17.Period.blankLoop
