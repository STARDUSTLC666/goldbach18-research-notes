import AllTables
/-! Consequences of the exhaustive classification without any restriction
on how an alternative 16-state machine names its internal states. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace TM17.Atlas
open Bound16 (Agrees Timing Correct Bad Missing haltAt)
open Prefix203 (machine stopTime)
def lift (u : Fin 16 → Fin 16) (c : Config 16) : Config 16 := (u c.1,c.2)

variable {m r : Machine 16} {u : Fin 16 → Fin 16} {c : Config 16} {s : Fin 16} {t : ℕ}

theorem renamedStep (e : rename u m r) (x : Config 16) :
    step m (lift u x)=(step r x).map (lift u) := by
  unfold step
  change Option.map _ (act m (u x.1) (x.2 0))=(Option.map _ (act r x.1 (x.2 0))).map _
  rw [e]
  cases act r x.1 (x.2 0) <;> rfl

theorem renamedRun (e : rename u m r) (x : Config 16) (j : ℕ) :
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

theorem assigned (a : Agrees m 193) (g : Missing m) :
    ∃ i, ∀ t, haltAt m (blank 0) t ↔ stopTime i=some t := by
  obtain ⟨v,i,_,e,r⟩ := classification a g
  refine ⟨i,fun j => ?_⟩
  have z := renamedHalt (s:=6) (t:=j) r
  rw [e] at z
  exact z.trans (Prefix203.exactStop i j)

theorem possible : ∀ i : Fin 24, stopTime i = none ∨ stopTime i=some 203 ∨
    stopTime i=some 204 ∨ stopTime i=some 208 ∨ stopTime i=some 237 ∨
    stopTime i=some 444 := by decide +kernel

theorem times (a : Agrees m 193) (h : haltAt m (blank 0) t) :
    t=203 ∨ t=204 ∨ t=208 ∨ t=237 ∨ t=444 := by
  obtain ⟨i,g⟩ := assigned a (Bound16.hasHole h)
  have z := possible i
  rw [(g _).mp h] at z
  simpa using z

theorem certifiedBarrier (a : Agrees m 193) (g : Timing m 0) :
    ¬∃ t, haltAt m (blank 0) t := by
  rintro ⟨j,h⟩
  obtain ⟨n,b,l⟩ := g _ h
  have := Prefix203.large (n:=n) b
  have ht := times a h
  omega

theorem prefixIff :
    (∃ m : Machine 16, Agrees m 193 ∧ Correct m 0) ↔
    ∀ n : ℕ, 4≤n → Even n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n := by
  constructor
  · rintro ⟨m,a,g⟩ n l ev
    by_contra! bad
    exact certifiedBarrier a g.2 (g.1.mpr ⟨n,l,ev,bad⟩)
  intro h
  obtain ⟨m,a,g⟩ := Bound16.restrictedIff.mpr h
  exact ⟨m,fun i l => a i (by omega),g⟩

theorem mustDiffer (g : Timing m 0) (stops : ∃ t, haltAt m (blank 0) t) :
    ∃ i, i<193 ∧ Bound16.ink m 0 i ≠ Bound16.ink Bound16.ref 0 i := by
  by_contra! h
  exact certifiedBarrier h g stops

end TM17.Atlas
#print axioms TM17.Atlas.times
#print axioms TM17.Atlas.certifiedBarrier
#print axioms TM17.Atlas.mustDiffer
#print axioms TM17.Atlas.prefixIff
