import TraceRun
/-! A matching machine that genuinely halts can do so at exactly one time. -/
set_option autoImplicit false
set_option maxHeartbeats 11000000
set_option maxRecDepth 12000
namespace TM17.Trace93
open Shortcut (haltAt)

def lift (u : Fin 17 → Fin 17) (c : Config 17) : Config 17 := (u c.1,c.2)

variable {m r : Machine 17} {u : Fin 17 → Fin 17} {c : Config 17} {s : Fin 17} {t : ℕ}

theorem renamedStep (e : rename u m r) (x : Config 17) :
    step m (lift u x)=(step r x).map (lift u) := by
  unfold step
  change Option.map _ (act m (u x.1) (x.2 0))=(Option.map _ (act r x.1 (x.2 0))).map _
  rw [e]
  cases act r x.1 (x.2 0) <;> rfl

theorem renamedRun (e : rename u m r) (x : Config 17) (j : ℕ) :
    run m (lift u x) j=(run r x j).map (lift u) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change (run m (lift u x) j).bind (step m)=((run r x j).bind (step r)).map _
    rw [ih]
    cases run r x j with
    | none => rfl
    | some y => exact renamedStep e y

theorem renamedHalt (e : rename u m r) :
    haltAt m (blank (u s)) t ↔ haltAt r (blank s) t := by
  change haltAt m (lift u (blank s)) t ↔ _
  unfold haltAt
  rw [renamedRun e]
  constructor
  · rintro ⟨y,a,b⟩
    obtain ⟨x,g,rfl⟩ := Option.map_eq_some_iff.mp a
    rw [renamedStep e] at b
    exact ⟨x,g,Option.map_eq_none_iff.mp b⟩
  · rintro ⟨x,g,b⟩
    exact ⟨_,by rw [g];rfl,by rw [renamedStep e,b];rfl⟩

def switch (i : Fin 17) : Fin 17 :=
  if i=0 then 4 else if i=1 then 0 else if i=4 then 1 else i

theorem silentRename : rename switch silent Shortcut.table := by
  unfold rename
  decide +kernel

theorem noSilent (t : ℕ) : ¬haltAt silent (blank 4) t :=
  fun h => Shortcut.blankSafe 0 t ((renamedHalt (s:=0) silentRename).mp h)

def stopped (m : Machine 17) (s : Fin 17) (t : ℕ) :=
  match iterate m (vacant s) t with
  | none => false
  | some x => (act m x.s x.here).isNone

theorem stopped_ok (h : stopped m s t=true) : haltAt m (blank s) t := by
  unfold stopped at h
  split at h
  · contradiction
  rename_i x e
  have a := iterate_sound e
  rw [view_vacant] at a
  refine ⟨view x,a,?_⟩
  unfold step
  change Option.map _ (act m x.s x.here)=none
  cases b : act m x.s x.here with
  | none => rfl
  | some z => rw [b] at h;contradiction

theorem realStop : haltAt stop (blank 4) 1024 :=
  stopped_ok (by decide +kernel)

theorem afterStop {i j : ℕ} (h : haltAt m c i) (lt : i<j) : run m c j=none := by
  obtain ⟨x,r,z⟩ := h
  have f : run m c (i+1)=none := by
    change (run m c i).bind (step m)=_
    rw [r,Option.bind_some,z]
  rw [show j=i+1+(j-(i+1)) by omega,run_add,f]
  rfl

theorem deterministic {i j : ℕ} (h : haltAt m c i) (g : haltAt m c j) : i=j := by
  rcases lt_trichotomy i j with a|a|a
  · obtain ⟨x,e,_⟩ := g
    rw [afterStop h a] at e;contradiction
  · exact a
  · obtain ⟨x,e,_⟩ := h
    rw [afterStop g a] at e;contradiction

theorem exactTime (h : Begins m s) (a : haltAt m (blank s) t) : t=1024 := by
  have hole : ∃ v b, act m v b=none := by
    obtain ⟨x,_,f⟩ := a
    unfold step at f
    exact ⟨x.1,x.2 0,Option.map_eq_none_iff.mp f⟩
  obtain ⟨u,b,_,e,g⟩ := classification h hole
  subst s
  have key := (renamedHalt g).mp a
  cases b
  · exact deterministic key realStop
  · exact (noSilent _ key).elim
end TM17.Trace93
#print axioms TM17.Trace93.exactTime
