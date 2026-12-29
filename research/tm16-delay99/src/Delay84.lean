import Path84
/-! Delayed two-cell observation, without any change to the machine. -/
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
namespace TM16.Bridge
open ZeroStart S

def resume84 : Zipper S := ⟨M,pad true 2 (pad false 5 []),[true,false,true]⟩
def Two (t : ℕ) := ∃ x, trace t=some x ∧ delay_signal x
def FirstTwo (t : ℕ) := 84 ≤ t ∧ Two t ∧ ∀ k, 84 ≤ k → k<t → ¬Two k

theorem time84 : trace 84=some (view resume84) := by
  have h : iter watch (seed D) 84=some resume84 := rfl
  have e : iter observe blank 84=some (view resume84) := by
    change iter observe (startAt D) _=_
    rw [←atStart,iterObserve,h]
    rfl
  exact ((agrees _ _).mp e).1

theorem later84 : iter delay_observe (view resume84) 152=some (row 8) := by
  have h : iter delay_watch resume84 152=some started := rfl
  rw [delay_iterObserve,h]
  apply congrArg some
  refine Prod.ext rfl (funext fun i => ?_)
  cases i with
  | negSucc k => exact SameBits.extend [true,true,false,false,false,false] 1 k
  | ofNat k => exact (SameBits.extend [true,false,true,true,true] 1 k).symm

theorem relax {x : Frame} (h : signal x) : delay_signal x := ⟨h.1,h.2.1,h.2.2.1⟩

theorem delaySuccess (n t : ℕ) (big : 8 ≤ n) (ev : Even n)
    (stop : Stops delay_observe (row n) t) :
    ∃ x, iter delay_observe (row n) t=some x ∧ signal x := by
  induction t using Nat.strongRecOn generalizing n with
  | ind t ih =>
    rcases delay_visit n big ev with ⟨_,d,h⟩|⟨_,d,h⟩
    · have hit := failureSignal n big
      have u : Stops delay_observe (row n) d :=
        ⟨_,h,(delay_observed _).mpr (relax hit)⟩
      obtain ⟨_,e,halt⟩ := stop
      have eq := Nat.le_antisymm (stop_split h ⟨_,e,halt⟩).1 (stop_split e u).1
      exact ⟨_,eq ▸ h,hit⟩
    obtain ⟨le,rest⟩ := stop_split h stop
    have pos : d ≠ 0 := by
      rintro rfl
      exact distinct _ big (Option.some.inj h)
    obtain ⟨x,e,v⟩ := ih (t-d) (by omega) (n+2) (by omega) (ev.add ⟨1,rfl⟩) rest
    have k := followed h e
    rw [Nat.add_sub_of_le le] at k
    exact ⟨x,k,v⟩

theorem delayedPath (k : ℕ) (early : ∀ i,84 ≤ i → i<84+k → ¬Two i) (x : Frame)
    (atEnd : trace (84+k)=some x) : iter delay_observe (view resume84) k=some x := by
  induction k generalizing x with
  | zero =>
    rw [time84] at atEnd
    exact atEnd
  | succ k ih =>
    change (trace (84+k)).bind step=some x at atEnd
    obtain ⟨y,h,e⟩ := Option.bind_eq_some_iff.mp atEnd
    have no : ¬delay_signal y := fun a => early (84+k) (by omega) (by omega) ⟨y,h,a⟩
    change (iter delay_observe _ k).bind delay_observe=_
    rw [ih (fun i b l => early i b (by omega)) y h,Option.bind_some]
    simpa [delay_observe,no] using e

theorem weaker {t : ℕ} (h : Event t) : Two t := by
  obtain ⟨x,a,b⟩ := h
  exact ⟨x,a,relax b⟩

theorem pre236 {t : ℕ} (h : Event t) : 236 ≤ t := by
  exact le_of_not_gt (fun u => ((agrees _ _).mp openRow).2 _ u h)

theorem delayFirst {t : ℕ} (h : FirstTwo t) : First t := by
  obtain ⟨lo,⟨x,e,test⟩,prior⟩ := h
  obtain ⟨k,rfl⟩ : ∃ k,t=84+k := ⟨t-84,by omega⟩
  have arrive := delayedPath k prior _ e
  have stop : Stops delay_observe (view resume84) k :=
    ⟨_,arrive,(delay_observed _).mpr test⟩
  obtain ⟨le,more⟩ := stop_split later84 stop
  obtain ⟨y,u,yes⟩ := delaySuccess 8 _ (by decide) ⟨4,rfl⟩ more
  have z := followed later84 u
  rw [Nat.add_sub_of_le le,arrive] at z
  refine ⟨⟨x,e,(Option.some.inj z).symm ▸ yes⟩,?_⟩
  intro j a v
  have := pre236 v
  exact prior j (by omega) a (weaker v)

theorem firstDelay {t : ℕ} (h : First t) : FirstTwo t := by
  have b := pre236 h.1
  refine ⟨by omega,weaker h.1,?_⟩
  intro k l r v
  classical
  have ex : ∃ i, 84 ≤ i ∧ Two i := ⟨k,l,v⟩
  have m := Nat.find_spec ex
  have small := Nat.find_min' ex (show 84 ≤ k ∧ Two k from ⟨l,v⟩)
  have early : FirstTwo (Nat.find ex) :=
    ⟨m.1,m.2,fun j a c u => Nat.find_min ex c ⟨a,u⟩⟩
  exact h.2 _ (by omega) (delayFirst early).1

theorem sameFirst (t : ℕ) : FirstTwo t ↔ First t := ⟨delayFirst,firstDelay⟩

theorem twoOutput {t : ℕ} (h : FirstTwo t) :
    ∃ n, Least n ∧ trace t=some (output n) ∧ n^2+908 ≤ 4*t :=
  decode (delayFirst h)

theorem delayedGoal :
    ((∃ t,84 ≤ t ∧ Two t) ↔ ∃ n, BadEven n) ∧
    (∀ t,84 ≤ t → Two t → ∃ n, BadEven n ∧ n ≤ 2*t+4) := by
  have ok (t : ℕ) (lo : 84 ≤ t) (u : Two t) : ∃ n,BadEven n ∧ n ≤ 2*t+4 := by
    classical
    have ex : ∃ i, 84 ≤ i ∧ Two i := ⟨t,lo,u⟩
    have m := Nat.find_spec ex
    have le := Nat.find_min' ex (show 84 ≤ t ∧ Two t from ⟨lo,u⟩)
    have v : FirstTwo (Nat.find ex) :=
      ⟨m.1,m.2,fun j a c b => Nat.find_min ex c ⟨a,b⟩⟩
    obtain ⟨n,b,c⟩ := signalGoal.2 _ (delayFirst v).1
    exact ⟨n,b,by omega⟩
  refine ⟨⟨?_,?_⟩,ok⟩
  · rintro ⟨t,l,a⟩
    obtain ⟨n,b,_⟩ := ok _ l a
    exact ⟨n,b⟩
  · intro bad
    obtain ⟨t,u⟩ := signalGoal.1.mpr bad
    have := pre236 u
    exact ⟨t,by omega,weaker u⟩
end TM16.Bridge
#print axioms TM16.Bridge.delayedGoal
#print axioms TM16.Bridge.sameFirst
#print axioms TM16.Bridge.twoOutput
