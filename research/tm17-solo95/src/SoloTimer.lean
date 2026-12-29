import ShiftExact
import SoloSpec
/-! Synchronize Solo17 with Shift17 at every odd candidate.
Each failed right trial costs four more ticks in Solo.
The cost of a left failure is unchanged. A success costs two more. -/
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 6300
namespace TM17.Solo
open Shift (winner num spent cut)
open Split (trialCost testTime)
variable {p q n k : ℕ}

def rights (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | u+1 => if (2*u+3).Prime ∧ (n-(2*u+3)).Prime then 0
    else (if (2*u+3).Prime then 1 else 0) + rights n u
def elapsed (n u : ℕ) := spent n u + 4*rights n u

def prior : ℕ → ℕ
  | 0 => 0
  | k+1 => prior k + rights (num k) (k+3)
def start (k : ℕ) := Shift.start k - 21 + 2*k + 4*prior k
def trigger (k : ℕ) := start k + elapsed (num k) (k+3)

theorem costPositive (e t : ℕ) : 0<trialCost e t := by
  have := Shift.trialFloor e t
  omega
theorem leftCost (p : ℕ) : leftTime p = Shift.leftTime p := by
  have h : 0<testTime p := costPositive _ _
  unfold leftTime Shift.leftTime rewindTime Shift.rewindTime
  omega
theorem rightCost (p q : ℕ) : rightTime p q = Shift.rightTime p q+4 := by
  have hp : 0<testTime p := costPositive _ _
  have hq : 0<testTime q := costPositive _ _
  unfold rightTime Shift.rightTime bothTime Shift.bothTime rewindTime Shift.rewindTime
  omega
theorem riseCost (p q x : ℕ) : riseTime p q x=Shift.riseTime p q x+2 := by
  have hp : 0<testTime p := costPositive _ _
  have hq : 0<testTime q := costPositive _ _
  have := costPositive (q-1) (p-1)
  unfold riseTime Shift.riseTime bothTime Shift.bothTime rewindTime Shift.rewindTime
  omega

def duration (p q : ℕ) := Shift.missTime p q + 4*(if p.Prime then 1 else 0)

theorem stepDown (hp : 3≤p) (odd : p%2=1) (hq : 3≤q)
    (fail : ¬(p.Prime ∧ q.Prime)) (l r : Bits) :
    Go table (duration p q) (point p q l r) (point (p-2) (q+2) l r) := by
  unfold duration Shift.missTime
  split
  · rename_i pr
    rw [Nat.mul_one,←rightCost]
    exact failRight pr hp (by omega) (fun h => fail ⟨pr,h⟩) l r
  rename_i cp
  have big : 5≤p := by
    by_contra! small
    exact cp (by rw [show p=3 by omega];decide)
  have even : ¬(p-1).Prime := fun h =>
    (Nat.prime_def_lt'.mp h).2 2 (by omega) (by omega) (by omega)
  rw [Nat.mul_zero,Nat.add_zero,←leftCost,←leftCost]
  exact (failLeft (by omega : 2≤p) cp q l r).plus
    (failLeft (by omega : 2≤p-1) even (q+1) l r)

theorem durationPlus (u : ℕ) (h : ¬ ((2*u+3).Prime ∧ (n-(2*u+3)).Prime)) :
    elapsed n (u+1)=duration (2*u+3) (n-(2*u+3)) + elapsed n u := by
  unfold elapsed duration
  rw [spent,rights,ite_eq_right h,ite_eq_right h]
  omega

theorem scanTime (u : ℕ) (hn : 2*u+4≤n) (l r : Bits) :
    Go table (elapsed n u) (here n (2*u+1) l r) (here n (winner n u) l r) := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [show 2*(u+1)+1=2*u+3 by omega,winner]
    split
    · rename_i good
      unfold elapsed
      rw [spent,rights,ite_eq_left good,ite_eq_left good]
      rfl
    rename_i miss
    rw [durationPlus u miss]
    have step := stepDown (by omega : 3≤2*u+3) (by omega)
      (by omega : 3≤n-(2*u+3)) miss l r
    rw [show 2*u+3-2=2*u+1 by omega,show n-(2*u+3)+2=n-(2*u+1) by omega] at step
    exact step.plus (ih (by omega))

theorem stageTime (g : Gold (num k)) :
    Go table (Shift.rowTime k+2+4*rights (num k) (k+3))
      (base (num k) [] (more [])) (base (num (k+1)) [] []) := by
  have t := scanTime (k+3) (by unfold num;omega : 2*(k+3)+4≤num k) [] (more [])
  unfold here at t
  rw [show 2*(k+3)+1=num k-3 by unfold num;omega,show num k-(num k-3)=3 by unfold num;omega] at t
  obtain ⟨h,e,_⟩ := Shift.timedSearch k [] []
  have win := h.2.2.2.1.resolve_left (by have := e.mp g;omega)
  let i := winner (num k) (k+3)
  have hi : i≤num k-3 := h.2.2.1
  have hn : 10≤num k := by unfold num;omega
  have eq : i+(num k-i)=num k := by omega
  have even : 2 ∣ num k := by unfold num;omega
  have f := Shift.cutOk (n:=num k) (by omega : 1≤num k-i)
  have pos : 0<cut (num k) (num k-i) := by
    by_contra! z
    exact f.2.2 2 (by omega) (by omega) even
  have s := riseAt (p:=i) (q:=num k-i) win.1 win.2 pos (by rw [eq]; exact f) [] []
  rw [riseCost,eq,show num k-1=num (k+1)-3 by unfold num;omega] at s
  exact (t.plus s).time (by unfold elapsed Shift.rowTime Shift.finish;unfold i;omega)

theorem ten : run table seed 555 = some (row 10) := by
  have a : Factor 6 3 2 := ⟨by decide,by decide,by intros;omega⟩
  have b : Factor 8 3 1 := by
    refine ⟨by decide,by decide,?_⟩
    intro d lo hi
    rw [show d=3 by omega]
    decide
  have g := iterate_sound (riseAt (by decide : Nat.Prime 3) (by decide : Nat.Prime 3)
    (by decide) a [] [])
  have h := iterate_sound (riseAt (by decide : Nat.Prime 5) (by decide : Nat.Prime 3)
    (by decide) b [] [])
  change run table (view (base 6 [] (more []))) 126 = some (row 8) at g
  change run table (view (base 8 [] (more []))) 352 = some (row 10) at h
  rw [padding] at g h
  rw [show 555=77+126+352 by decide,run_add,run_add,boot,Option.bind_some,g,Option.bind_some,h]

theorem startEq (k : ℕ) : start (k+1) =
    start k + (Shift.rowTime k+2+4*rights (num k) (k+3)) := by
  have := Shift.startFloor k
  unfold start
  rw [Shift.start,prior]
  omega

theorem atStart (prev : ∀ u<k, Gold (num u)) :
    run table seed (start k) = some (row (num k)) := by
  induction k with
  | zero => exact ten
  | succ k ih =>
    have h := iterate_sound (stageTime (prev k (by omega)))
    rw [padding] at h
    rw [startEq,run_add,ih (fun u l => prev u (by omega)),Option.bind_some]
    exact h

theorem synchrony (k : ℕ) :
    trigger k + 21 = Shift.trigger k + 2*k + 4*(prior k + rights (num k) (k+3)) := by
  have := Shift.startFloor k
  unfold trigger elapsed start Shift.trigger
  omega

end TM17.Solo
#print axioms TM17.Solo.scanTime
#print axioms TM17.Solo.stageTime
#print axioms TM17.Solo.atStart
#print axioms TM17.Solo.synchrony
