import SoloSpec
/-! A marker at distance d to the left of D.
An initial sweep builds the same gate that a prime test of d would
produce, for arbitrary d. No primality assumption on d is used. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5700
namespace TM17.Solo.Port
open Split (testTime trialCost)
variable {d n : ℕ}

def seedAt (d : ℕ) : Config 17 := (3, fun i : ℤ => decide (i= -(d:ℤ)))
def entrance (d : ℕ) := R (k:=17) 3 (zero (d-1) [true,false,false]) (zero 7 [])
def port (n : ℕ) (r : Bits) := gate n 0 [false] (true::true::false::r)
def ready (n : ℕ) := view (port n [])

theorem initial (hd : 2≤d) : view (entrance d) = seedAt d := by
  refine Prod.ext rfl ?_
  funext i
  cases i with
  | ofNat j =>
    cases j with
    | zero => exact (decide_eq_false (by omega : ¬(0:ℤ)= -(d:ℤ))).symm
    | succ j =>
      change (zero 6 [])[j]?.getD false=decide (((j+1:ℕ):ℤ)= -(d:ℤ))
      rw [allZero_zero 6 allZero_nil j,decide_eq_false (by omega)]
  | negSucc j =>
    apply Bool.eq_iff_iff.mpr
    change (zero (d-1) [true,false,false])[j]?.getD false=true ↔
      decide (Int.negSucc j= -(d:ℤ))=true
    have h (i : ℕ) : ([true,false,false][i]?).getD false=true ↔ i=0 := by
      cases i with
      | zero => simp
      | succ i => simp;exact allZero_zero 2 allZero_nil i
    rw [read_rep,h,decide_eq_true_eq]
    simp only [Bool.false_eq_true,and_false,false_or]
    omega

theorem pad (n : ℕ) : view (port n (more []))=ready n := by
  refine Prod.ext rfl ?_
  funext i
  cases i with
  | negSucc _ => rfl
  | ofNat j =>
    cases j with
    | zero => rfl
    | succ j =>
      cases j with
      | zero => rfl
      | succ j =>
        cases j with
        | zero => rfl
        | succ j => exact (allZero_zero 3 allZero_nil j).trans (allZero_zero 1 allZero_nil j).symm

theorem opening (hd : 2≤d) : Go table (2*d+17) (entrance d) (port d (more [])) := by
  obtain ⟨k,rfl⟩ : ∃ k, d=k+2 := ⟨d-2,by omega⟩
  let u := [false,true,true,false,false,false]
  let v := [false,false]
  have a : Go table 16 (entrance (k+2))
      (L 7 (zero k (true::v)) (true::true::u)) := rfl
  have b := Go.sweepL (show act table 7 false=some (false,false,7) from rfl)
    k (true::v) (true::true::u)
  have c : Go table 2 (L 7 (true::v) (zero k (true::true::u)))
      (R 0 v (zero (k+1) (true::true::u))) := rfl
  have h := Go.sweepR (show act table 0 false=some (true,true,0) from rfl)
    (k+1) v (true::true::u)
  have j : Go table 2 (R 0 (one (k+1) v) (true::true::u))
      (port (k+2) (more [])) := rfl
  exact ((((a.plus b).plus c).plus h).plus j).time (by omega)

theorem headStart (hd : 2≤d) : run table (seedAt d) (2*d+17) = some (ready d) := by
  rw [←initial hd,←pad]
  exact iterate_sound (opening hd)

def charge (d : ℕ) := 17 + 6 + (trialCost 1 (d-1)-1)
def exit (d a : ℕ) := gate (d+2) a [false] [true,true,false]
theorem fork (hd : 2≤d) :
    ∃ a, Factor (d+2) 2 a ∧ Go table (charge d) (port d (more [])) (exit d a) := by
  have start := rightLaunch (by omega : 1≤d) (by decide : 2≤2) [] (more [])
  have right : Go table 17 (port d (more [])) (signal d 2 [] (more [])) :=
    start.plus (prime Nat.prime_two _ _)
  obtain ⟨a,h,g⟩ := bounded (by omega : 1≤d) (by decide : 1≤2) [] []
  exact ⟨a,h,(right.plus (join d (by decide : 1≤2) [] [])).plus g⟩

theorem oddStep (hd : 2≤d) (odd : d%2=1) :
    run table (ready d) (charge d)=some (ready (d+2)) := by
  obtain ⟨a,h,g⟩ := fork hd
  have dv := h.1
  have small := h.2.1
  have z : a=0 := by
    by_contra ne
    rw [show a=1 by omega] at dv
    omega
  rw [z] at g
  rw [←pad d]
  exact iterate_sound g

def launchCost (d : ℕ) := 2*d+17+charge d+rewindTime (d+2) 1+(d+2+6)
theorem evenStep (hd : 2≤d) (even : 2∣d) :
    run table (seedAt d) (launchCost d) = some (row (d+4)) := by
  obtain ⟨a,h,g⟩ := fork hd
  have small := h.2.1
  have one : a=1 := by
    by_contra ne
    exact h.2.2 2 (by omega) (by decide) (by omega)
  rw [one] at g
  have j := (opening hd).plus g
  have k := j.plus (rewind (by decide : 0<1) (by omega : 1≤d+2) [false] [true,true,false])
  have out := k.plus (launch (by omega : 2≤d+2) [] [true,true,false])
  rw [←initial hd]
  exact iterate_sound out

end TM17.Solo.Port
#print axioms TM17.Solo.Port.headStart
#print axioms TM17.Solo.Port.oddStep
#print axioms TM17.Solo.Port.evenStep
