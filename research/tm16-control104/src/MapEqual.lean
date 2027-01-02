import MapTwin
/-! The recolored machine traverses the same states, makes the same moves
and reports the same numbers at exactly the same times. -/
set_option autoImplicit false
namespace QuickMap
open QuickStream ZeroStart

def recolored (t : ℕ) := (advance^[t]) start

theorem bisim (t : ℕ) :
    ∃ a b, trace t=frame a ∧ recolored t=frame b ∧ Twin a b := by
  induction t with
  | zero =>
    have e : start=frame (seed (0 : Q)) := by
      refine Prod.ext rfl ?_
      funext i
      cases i <;> simp [seed,frame,cells,start]
    exact ⟨_,_,e,e,.base 0 [] [] rfl⟩
  | succ t ih =>
    obtain ⟨a,b,u,v,h⟩ := ih
    have w : recolored (t+1)=advance (recolored t) := Function.iterate_succ_apply' _ _ _
    rw [show trace (t+1)=go (trace t) from runAdd start t 1,w,u,v,frameStep,smallStep]
    exact ⟨_,_,rfl,rfl,h.next⟩

theorem aligned (t : ℕ) :
    (trace t).1=(recolored t).1 ∧
    (table (trace t).1 ((trace t).2 0)).2.1=(alt (recolored t).1 ((recolored t).2 0)).2.1 ∧
    ((trace t).1=12 → trace t=recolored t) := by
  obtain ⟨a,b,u,v,h⟩ := bisim t
  rw [u,v]
  obtain ⟨s,d,c,_⟩ := h.same
  refine ⟨s,?_,fun e => congrArg frame (c e)⟩
  have read (z : QZ) : (frame z).2 0=front z.fore := List.headD_eq_getD.symm
  rw [read,read]
  exact d

theorem alarmIff (t : ℕ) : alarm (recolored t) ↔ alarm (trace t) := by
  obtain ⟨u,_,e⟩ := aligned t
  exact ⟨fun b => by rwa [e (u.trans b.1)],fun b => by rwa [←e b.1]⟩

theorem equalOutput (t n : ℕ) : recolored t=QuickStream.output n ↔ trace t=QuickStream.output n := by
  obtain ⟨u,_,e⟩ := aligned t
  constructor
  · intro h
    exact (e (u.trans (congrArg Prod.fst h))).trans h
  · intro h
    exact (e (congrArg Prod.fst h)).symm.trans h

theorem alerts : (∃ t, alarm (recolored t)) ↔ ∃ n, BadEven n := by
  simp_rw [alarmIff]
  exact signals

theorem once (n : ℕ) (h : 4≤n) : BadEven n ↔ ∃! t, recolored t=QuickStream.output n := by
  unfold ExistsUnique
  simp_rw [equalOutput]
  exact exactly n h

theorem correct (t n : ℕ) (h : 4≤n) (e : recolored t=QuickStream.output n) :
    BadEven n ∧ (n+1)^2+301 ≤ 2*t ∧ n ≤ 2*t+4 :=
  sound h ((equalOutput _ _).mp e)

theorem changed : alt 6 false ≠ table 6 false := by decide +kernel

end QuickMap
#print axioms QuickMap.aligned
#print axioms QuickMap.alerts
#print axioms QuickMap.once
#print axioms QuickMap.correct
