import ParityRows
import Witness
/-! Match the first parity trigger to the very first genuine R99
three-cell signal on the same uninterrupted blank run. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace TM16.Bridge
open ZeroStart S

theorem parityPrefix {n : ℕ} (h : Least n) (m : ℕ) (lo : 8 ≤ m) (hi : m ≤ n)
    (ev : Even m) : Path phase_observe blank (row m) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases b : m=8
    · subst m
      exact ⟨_,phase_openRow⟩
    obtain ⟨k,eq⟩ := ev
    have prev : Even (m-2) := ⟨k-1,by omega⟩
    have past := ih (m-2) (by omega) (by omega) (by omega) prev
    rcases phase_visit _ (by omega) prev with ⟨bad,_⟩|⟨_,go⟩
    · have u := h.2 (m-2) ⟨by omega,prev,fun p q a c e => bad ⟨p,q,a,c,e⟩⟩
      omega
    rw [show m-2+2=m by omega] at go
    exact past.trans go

theorem parityEntry {n : ℕ} (h : Least n) :
    ∃ u, phase_First u ∧ trace u=some (phase_finishWord n) := by
  have lo := small h.1
  have past := parityPrefix h n lo le_rfl h.1.2.1
  rcases phase_visit n lo h.1.2.1 with ⟨_,go⟩|⟨⟨p,q,a,b,c⟩,_⟩
  · obtain ⟨u,b⟩ := past.trans go
    exact ⟨u,(phase_firstIff u).mpr ⟨_,b,(phase_observed _).mpr
      (phase_failureSignal n lo h.1.2.1)⟩,((phase_agrees _ _).mp b).1⟩
  exact (h.1.2.2 p q a b c).elim

theorem realEntry {n : ℕ} (h : Least n) :
    ∃ u, First (u+n+9) ∧ trace u=some (phase_finishWord n) := by
  have big := large h.1
  obtain ⟨k,e⟩ := h.1.2.1
  have even : Even (n-2) := ⟨k-1,by omega⟩
  obtain ⟨past,pair⟩ := reachPast h (n-2) (by omega) (by omega) even
  obtain ⟨u,_,b⟩ := priorPoint _ (by omega) even pair past
  rw [show n-2+2=n by omega] at b
  rcases sweep n (n-4) 4 [] [false,false] (by omega) (by omega) (by omega) with
      ⟨_,path⟩|⟨p,q,_,_,a,c,eq,_⟩
  · have start : Path observe (row n) (phase_finishWord n) := by
      rw [←padRow]
      exact liftPath path
    obtain ⟨d,move⟩ := start
    have entry := followed b move
    obtain ⟨fin,_⟩ := cascadeFrom (u+1+d) (n-2) [false,false] (by omega) entry
    have last : iter observe blank (u+1+d+n+9)=some (terminal n) := by
      unfold terminal
      rw [show n-3+1=n-2 by omega,show u+1+d+n+9=u+1+d+(n-2)+11 by omega]
      exact fin
    exact ⟨_,(firstIff _).mpr ⟨_,last,(observed _).mpr (failureSignal n (by omega))⟩,
      ((agrees _ _).mp entry).1⟩
  · exact (h.1.2.2 p q a c eq).elim

theorem sync {n : ℕ} (h : Least n) :
    ∃ u, phase_First u ∧ First (u+n+9) ∧ trace u=some (phase_finishWord n) := by
  obtain ⟨u,a,e⟩ := parityEntry h
  obtain ⟨v,c,b⟩ := realEntry h
  have le : u ≤ v := by
    by_contra! j
    exact a.2 v j ⟨_,b,phase_failureSignal n (small h.1) h.1.2.1⟩
  have same : trace (u+n+9)=trace (v+n+9) := by
    rw [Nat.add_assoc,Nat.add_assoc v]
    unfold trace at e b ⊢
    rw [iter_add,iter_add step blank v,e,b]
  have ge : v ≤ u := by
    by_contra! j
    apply c.2 (u+n+9) (by omega)
    unfold Event
    rw [same]
    exact c.1
  rw [show v=u by omega] at c
  exact ⟨u,a,c,e⟩

theorem pureFirst {u : ℕ} (a : phase_First u) :
    ∃ n, Least n ∧ First (u+n+9) ∧ trace (u+n+9)=some (output n) ∧
      n^2+908 ≤ 4*(u+n+9) ∧
      ∀ k, (∃ x,trace u=some x ∧ Word k x) ↔ k+1=n := by
  obtain ⟨w,tr⟩ := signalGoal.1.mpr (phase_signalGoal.1.mp ⟨u,a.1⟩)
  obtain ⟨_,_,z⟩ := earlier tr
  obtain ⟨n,h,_,_⟩ := decode z
  obtain ⟨v,f,c,e⟩ := sync h
  have ve : v=u := by
    rcases lt_trichotomy v u with j|j|j
    · exact (a.2 v j f.1).elim
    · exact j
    · exact (f.2 u j a.1).elim
  subst v
  obtain ⟨m,i,r,clock⟩ := decode c
  have mn := Nat.le_antisymm (i.2 _ h.1) (h.2 _ i.1)
  subst m
  refine ⟨n,h,c,r,clock,?_⟩
  intro k
  rw [e]
  simp only [Option.some.injEq,exists_eq_left',phase_finishWord,markAt]
  have := small h.1
  omega
end TM16.Bridge
#print axioms TM16.Bridge.sync
#print axioms TM16.Bridge.pureFirst
