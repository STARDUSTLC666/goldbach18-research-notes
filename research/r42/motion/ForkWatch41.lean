import ForkPast41
/-! Four state readings suffice to predict the first two-cycle. No head,
position, direction or tape information is used in the test. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4000
namespace New18.Room.Fork41
open Orbit31
variable {x : FullConf} {t i : ℕ}

private lemma qd (s : x.1=.Q) : (fullStep x).1=.D ↔ x.2 0=false := by
  cases a : x.2 0 <;> simp [fullStep,action,s,a]

private lemma d2 (s : x.1=.D) : (fullStep (fullStep x)).1=.Q ↔
    x.2 0=true ∧ x.2 (-1)=true := by
  cases a : x.2 0
  · cases b : x.2 1 <;> simp [fullStep,action,s,a,b]
  cases b : x.2 (-1) <;> simp [fullStep,action,s,a,b]

private lemma q3 (s : x.1=.Q) : (fullStep (fullStep (fullStep x))).1=.O ↔
    x.2 0=true ∧ x.2 (-1)=false ∧ x.2 (-2)=false := by
  cases a : x.2 0 <;> cases b : x.2 (-1) <;> cases c : x.2 (-2) <;>
    simp [fullStep,action,s,a,b,c]

def signal (x : FullConf) := x.1=.Q ∧ (run fullStep x 1).1=.D ∧
    (run fullStep x 3).1=.Q ∧ (run fullStep x 6).1=.O

theorem signal_iff : signal x ↔ Corner x := by
  have three (s : x.1=.Q) (a : x.2 0=false) :
      (run fullStep x 3).1=.Q ↔ x.2 (-1)=true ∧ x.2 (-2)=true := by
    have d := (qd s).mpr a
    change (fullStep (fullStep (fullStep x))).1=.Q ↔ _
    rw [d2 d]
    simp [fullStep,action,s,a]
  have six (s : x.1=.Q) (a : x.2 0=false) (b : x.2 (-1)=true) (c : x.2 (-2)=true) :
      (run fullStep x 6).1=.O ↔ x.2 (-3)=true ∧ x.2 (-4)=false ∧ x.2 (-5)=false := by
    have q := (three s a).mpr ⟨b,c⟩
    change (fullStep (fullStep (fullStep (run fullStep x 3)))).1=.O ↔ _
    rw [q3 q]
    simp [run,fullStep,action,s,a,b,c]
  constructor
  · rintro ⟨s,d,q,e⟩
    have a := (qd s).mp d
    obtain ⟨b,c⟩ := (three s a).mp q
    exact ⟨s,a,b,c,(six s a b c).mp e⟩
  rintro ⟨s,a,b,c,g⟩
  exact ⟨s,(qd s).mpr a,(three s a).mpr ⟨b,c⟩,(six s a b c).mpr g⟩

theorem forecast (h : signal (run fullStep x t)) : firstLocked x (t+20) :=
  at_corner (signal_iff.mp h)

theorem watch_iff : firstLocked fullBlank i ↔
    ∃ t, signal (run fullStep fullBlank t) ∧ i=t+20 := by
  constructor
  · intro h
    obtain ⟨u,n,b,e⟩ := first_iff_hit.mp h
    refine ⟨u+n,signal_iff.mpr ?_,e⟩
    rw [run_add,(word_go b.2 b.1).1]
    exact b.2.2.2
  rintro ⟨u,s,rfl⟩
  exact forecast s

theorem repeat_iff_signal : ¬FullNoRepeat ↔ ∃ t, signal (run fullStep fullBlank t) := by
  constructor
  · intro h
    obtain ⟨u,n,b⟩ := detect_iff.mp h
    obtain ⟨t,s,_⟩ := watch_iff.mp b.lock.1
    exact ⟨t,s⟩
  rintro ⟨t,s⟩
  exact first_repeats (forecast s)
end New18.Room.Fork41
#print axioms New18.Room.Fork41.signal_iff
#print axioms New18.Room.Fork41.watch_iff
#print axioms New18.Room.Fork41.repeat_iff_signal
