import SoloTimer
/-! At the end of a failed row, E takes one step into M.
M and B then alternate. The E predecessor rules out earlier recurrence. -/
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 6200
namespace TM17.Solo
open Shift (num firstMiss noHit)
variable {n k q : ℕ}

def lastE (q : ℕ) (l r : Bits) :=
  L (k:=17) 4 (true::false::true::false::false::l) (true::field q r)

theorem beforeBounce (hq : 3≤q) (miss : ¬q.Prime) (l r : Bits) :
    Go table (rightTime 3 q-1) (point 3 q l r) (lastE q l r) := by
  obtain ⟨ha,bd⟩ := positive (by omega : 2≤q) miss
  have t := (toRight (by decide : Nat.Prime 3) (by omega : 2≤q) l r).plus (test (by omega : 2≤q) _ _).2
  have s := (t.plus (rewind ha bd _ _)).plus (cross (3-1) _ _)
  have q7 : Go table 7 (home 2 l (field q r)) (lastE q l r) := rfl
  exact (s.plus q7).time (by unfold rightTime bothTime;omega)

theorem lastPass (u : ℕ) (hn : 2*u+6≤n) (bad : ¬Gold n) (l r : Bits) :
    0<elapsed n (u+1) ∧
    Go table (elapsed n (u+1)-1) (here n (2*u+3) l r) (lastE (n-3) l r) := by
  induction u with
  | zero =>
    have pr : Nat.Prime 3 := by decide
    have m : ¬(n-3).Prime := fun h => noHit bad 0 (by omega) ⟨pr,h⟩
    have h : elapsed n (0+1)=rightTime 3 (n-3) := by
      rw [durationPlus 0 (noHit bad 0 (by omega))]
      change duration 3 (n-3) + 0=_
      unfold duration Shift.missTime
      rw [ite_eq_left pr,ite_eq_left pr,rightCost,Nat.add_zero]
    rw [h]
    exact ⟨by unfold rightTime;omega,beforeBounce (by omega) m l r⟩
  | succ u ih =>
    obtain ⟨pos,w⟩ := ih (by omega)
    have m := noHit bad (u+1) (by omega)
    have s := stepDown (by omega : 3≤2*(u+1)+3) (by omega)
      (by omega : 3≤n-(2*(u+1)+3)) m l r
    rw [show 2*(u+1)+3-2=2*u+3 by omega,
        show n-(2*(u+1)+3)+2=n-(2*u+3) by omega] at s
    rw [durationPlus _ m]
    exact ⟨by omega,(s.plus w).time (by omega)⟩


theorem beforeTrigger (f : firstMiss k) :
    0<trigger k ∧ run table seed (trigger k-1)=some (view (lastE (num k-3) [] [])) := by
  obtain ⟨pos,q⟩ := lastPass (k+2) (by unfold num; omega : 2*(k+2)+6≤num k) f.2 [] []
  rw [show 2*(k+2)+3=num k-3 by unfold num;omega] at q
  rw [show k+2+1=k+3 by omega] at pos q
  unfold here at q
  rw [show num k-(num k-3)=3 by unfold num;omega] at q
  refine ⟨by unfold trigger; omega,?_⟩
  rw [show trigger k-1=start k+(elapsed (num k) (k+3)-1) by unfold trigger; omega,
    run_add,atStart f.1,Option.bind_some]
  exact iterate_sound q

def atB (n : ℕ) := R (k:=17) 1 [false,true,false,false] (false::one (n-1) [false])
def atM (n : ℕ) := point 1 (n-1) [] []

theorem bounce (f : firstMiss k) : run table seed (trigger k) = some (view (atM (num k))) := by
  obtain ⟨pos,h⟩ := beforeTrigger f
  have s : Go table 1 (lastE (num k-3) [] []) (point 1 ((num k-3)+2) [] []) := rfl
  rw [show num k-3+2=num k-1 by unfold num;omega] at s
  rw [show trigger k=trigger k-1+1 by omega,run_add,h,Option.bind_some]
  exact iterate_sound s

theorem loopForm (f : firstMiss k) {i : ℕ} (hi : trigger k≤i) :
    run table seed i = if (i-trigger k)%2=0 then some (view (atM (num k)))
      else some (view (atB (num k))) := by
  induction i,hi using Nat.le_induction with
  | base => rw [Nat.sub_self,Nat.zero_mod,ite_eq_left rfl,bounce f]
  | succ i hi ih =>
    rw [run_add,ih]
    by_cases e : (i-trigger k)%2=0
    · rw [ite_eq_left e,Option.bind_some,ite_eq_right (by omega : (i+1-trigger k)%2≠0)]
      exact iterate_sound (show Go table 1 (atM (num k)) (atB (num k)) from rfl)
    rw [ite_eq_right e,Option.bind_some,ite_eq_left (by omega : (i+1-trigger k)%2=0)]
    exact iterate_sound (show Go table 1 (atB (num k)) (atM (num k)) from rfl)

end TM17.Solo
#print axioms TM17.Solo.beforeTrigger
#print axioms TM17.Solo.bounce
#print axioms TM17.Solo.loopForm
