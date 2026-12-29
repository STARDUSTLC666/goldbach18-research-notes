import PocketTest
/-! The q=2 growth trap of CrossDouble also works with arbitrary
extra tape to the left of its guard. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace TM17.Next.Pocket
open Cross
def stalled (l : Bits) (p : ℕ) (r : Bits) := gate p 0 l (word r)

theorem stalledPad (l : Bits) (p : ℕ) :
    view (stalled l p (more []))=view (stalled l p []) := by
  refine Prod.ext rfl ?_
  funext i
  cases i with
  | negSucc j => rfl
  | ofNat j =>
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
    | j+8 => rfl

theorem stalledStep (l : Bits) (p : ℕ) :
    ∃ t, 0<t ∧ run cut (view (stalled l p [])) t=some (view (stalled l (p+2) [])) := by
  have h : Go cut 21 (stalled l p (more [])) (post (trial 0 p l (word []))) := rfl
  obtain ⟨a,⟨_,bd,_⟩,g⟩ := ColorCore.bounded rulesCut 0 p (p+2) (by omega) l (word [])
  have eq : a=0 := by omega
  rw [eq] at g
  have latter : Go cut (Split.trialCost 0 p-1) (post (trial 0 p l (word []))) (stalled l (p+2) []) :=
    cutCancel (show Go cut 1 (trial 0 p l (word [])) (post (trial 0 p l (word []))) from rfl)
      (by rw [Split.trialCost];omega) g
  rw [←stalledPad l p]
  exact ⟨_,by omega,iterate_sound (h.plus latter)⟩

theorem tall (l : Bits) (p i : ℕ) :
    ∃ t, i≤t ∧ run cut (view (stalled l p [])) t=some (view (stalled l (p+2*i) [])) := by
  induction i with
  | zero => exact ⟨0,le_rfl,rfl⟩
  | succ i ih =>
    obtain ⟨u,a,g⟩ := ih
    obtain ⟨v,b,h⟩ := stalledStep (l : Bits) (p+2*i)
    refine ⟨u+v,by omega,?_⟩
    rw [run_add,g,show p+2*(i+1)=p+2*i+2 by omega]
    exact h

theorem stalledDead (l : Bits) (p : ℕ) : ¬Live (view (stalled l p [])) := by
  intro live
  obtain ⟨i,_,y,h,sig⟩ := live 0
  obtain ⟨t,le,g⟩ := tall l p (i+1)
  obtain ⟨b,rfl⟩ : ∃ b,t=i+(1+b) := ⟨t-i-1,by omega⟩
  rcases sig with d|⟨n,_,_,rfl⟩
  · rw [run_add] at g
    obtain ⟨z,u,v⟩ := Option.bind_eq_some_iff.mp g
    have e := project u
    rw [h] at e
    obtain rfl := Option.some.inj e
    rw [run_add] at v
    have k : step cut y=none := by simp [step,cut,d.1,d.2]
    change (step cut y).bind _=some _ at v
    rw [k] at v;contradiction
  have e := project g
  rw [run_add,h,Option.bind_some] at e
  rcases finalStates n (1+b) with k|k
  · rw [k] at e
    exact absurd (show (12:Fin 17)=3 from congrArg Prod.fst (Option.some.inj e)) (by decide)
  rw [k] at e
  exact absurd (show (1:Fin 17)=3 from congrArg Prod.fst (Option.some.inj e)) (by decide)

end TM17.Next.Pocket
#print axioms TM17.Next.Pocket.stalledDead
