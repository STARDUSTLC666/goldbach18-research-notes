import HeadLayer
/-! Absolute coordinates of the timed layers and of the terminal oscillation. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
namespace New18.Head
open Tick (schedule width Prior arrive at_bad increasing active bad_before)
variable {t i j k r : ℕ}

lemma boot : pos 26=0 ∧ ∀ i : Fin 27, -2≤pos i.val ∧ pos i.val≤6 := by
  decide +kernel

theorem origin (h : Prior k) : pos (schedule k)=(k:ℤ) := by
  induction k with
  | zero => exact boot.1
  | succ k ih =>
    have l : Prior k := fun n a => h n (by omega)
    have u := successful (k:=k) (h _ (by omega) (by omega) (by omega))
    unfold pos
    rw [schedule,shift_add,show run step blank (schedule k)=_ from arrive l,u.box.net]
    have := ih l
    unfold pos at this
    omega

lemma offset (h : Prior k) (i : ℕ) :
    pos (schedule k+i) = (k:ℤ)+shift (pair (2*k+2) 2) i := by
  rw [pos,shift_add,show run step blank (schedule k)=_ from arrive h]
  exact congrArg (· + _) (origin h)

lemma relative (h : Prior k) (l : schedule k≤i) :
    pos i=(k:ℤ)+shift (pair (2*k+2) 2) (i-schedule k) := by
  simpa only [Nat.add_sub_of_le l] using offset h (i-schedule k)

theorem band (h : Prior k) (l : schedule k≤i) (u : i≤schedule (k+1)) :
    (k:ℤ)-2≤pos i ∧ pos i≤3*(k:ℤ)+9 := by
  rw [relative h l]
  rw [schedule] at u
  have f : i-schedule k≤width k := by omega
  by_cases z : Represents (2*k+4)
  · have := (successful z).box.fits f;omega
  have := (failed z).1.fits f;omega

theorem past (h : Prior k) (l : i≤schedule k) : pos i≤3*(k:ℤ)+6 := by
  induction k with
  | zero =>
    rw [schedule] at l
    exact (boot.2 ⟨i,by omega⟩).2
  | succ k ih =>
    have w : Prior k := fun n a => h n (by omega)
    by_cases a : i≤schedule k
    · have := ih w a;omega
    have := band w (show schedule k≤i by omega) l
    omega

lemma stop_origin (f : FirstBad (2*k+4)) : pos (schedule (k+1))=(k:ℤ) := by
  rw [schedule,offset (k:=k) f.2.2.2,(failed f.2.2.1).1.net,add_zero]

lemma unit_shift (q m : ℕ) :
    shift (pair 1 q) (2*m+1)=1 ∧ shift (pair 1 q) (2*m+2)=2 := by
  induction m with
  | zero => exact ⟨rfl,rfl⟩
  | succ m ih =>
    rw [show 2*(m+1)+1=2*m+2+1 by omega,show 2*(m+1)+2=2*m+2+2 by omega]
    constructor
    · rw [shift_add,ih.2,(unit_cycle q m).2];rfl
    rw [shift_add,ih.2,(unit_cycle q m).2];rfl

theorem unit_range (f : FirstBad (2*k+4)) (u : schedule (k+1)≤i) :
    (k:ℤ)≤pos i ∧ pos i≤(k:ℤ)+2 := by
  obtain e|e := eq_or_lt_of_le u
  · rw [←e,stop_origin f];omega
  have a := stop_origin f
  unfold pos at *
  rw [show i=schedule (k+1)+(i-schedule (k+1)) by omega,shift_add,a,at_bad f]
  set m := i-schedule (k+1)
  have z := unit_shift (2*k+3) ((m-1)/2)
  have : m=2*((m-1)/2)+1 ∨ m=2*((m-1)/2)+2 := by omega
  rcases this with v|v
  · rw [←v] at z;omega
  rw [←v] at z;omega

theorem future (h : Prior k) (l : schedule k≤i) : (k:ℤ)-2≤pos i := by
  have m := increasing.monotone (Nat.zero_le k)
  rw [schedule] at m
  obtain ⟨j,u,v⟩ := active (show 26≤i by omega)
  have r : k≤j := by
    by_contra! z
    have : schedule (j+1)≤schedule k := increasing.monotone z
    omega
  by_cases a : Prior j
  · have := (band a u v.le).1;omega
  obtain ⟨r,p,f⟩ := bad_before a
  have b : k≤r := by
    by_contra! z
    exact f.2.2.1 (h _ (by omega) f.1 f.2.1)
  have := (unit_range f ((increasing.monotone p).trans u)).1
  omega

lemma all_left (i : ℕ) : -2≤pos i := by
  by_cases l : i≤26
  · exact (boot.2 ⟨i,by omega⟩).1
  exact future (k:=0) (by intro n l e h;omega) (by rw [schedule];omega)
end New18.Head
#print axioms New18.Head.origin
#print axioms New18.Head.band
#print axioms New18.Head.past
#print axioms New18.Head.unit_range
#print axioms New18.Head.future
