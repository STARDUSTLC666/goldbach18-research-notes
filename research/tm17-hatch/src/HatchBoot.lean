import HatchRow
/-! Two inputs for the same table. A starts a row on just three marks.
D starts rows with programmable delays and joins arbitrary finite queues. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace TM17.Hatch

variable {t p q k n : ℕ} {l r : Bits}

theorem unshift {z : Tape 17} (hp : 2≤p) (ht : 0<t)
    (g : Go machine t (point p q l r) z) : Go machine (t+1) (frame p q l r) z := by
  obtain ⟨j,rfl⟩ : ∃ j,p=j+2 := ⟨p-2,by omega⟩
  let x := (frame (j+2) q l r).left
  let y := (frame (j+2) q l r).right
  have a : Go machine 2 (frame (j+2) q l r) (L 6 x.tail (true::false::y)) := rfl
  have b : Go machine 1 (point (j+2) q l r) (L 6 x.tail (true::false::y)) := rfl
  exact (a.plus (cancel b ht g)).time (by omega)

def sparse (n : ℕ) (l r : Bits) : Tape 17 :=
  R 0 (false::false::l) (zero (n-2) (true::false::false::true::true::false::r))

theorem makeFrame (hn : 4≤n) (l r : Bits) :
    Go machine (n-1) (sparse n l r) (frame (n-2) 2 (pad 0 l) r) := by
  obtain ⟨e,rfl⟩ : ∃ e,n=e+4 := ⟨n-4,by omega⟩
  let y := true::false::false::true::true::false::r
  let x := false::true::false::false::l
  have a : Go machine 2 (sparse (e+4) l r) (R 13 x (zero e y)) := rfl
  have b := Go.sweepR (show act machine 13 false=some (true,true,13) from rfl) e x y
  have c : Go machine 1 (R 13 (one e x) y) (frame (e+4-2) 2 (pad 0 l) r) := rfl
  exact ((a.plus b).plus c).time (by omega)

theorem sparseStart {z : Tape 17} (hn : 4≤n) (ht : 0<t)
    (g : Go machine t (lane n (pad 0 l) r) z) :
    Go machine (t+n) (sparse n l r) z :=
  ((makeFrame hn l r).plus (unshift (p:=n-2) (q:=2) (by omega) ht g)).time (by omega)

theorem sparseView (hn : 4≤n) :
    view (sparse n [] []) =
    (0,fun i : ℤ => decide (i=(n:ℤ)-2 ∨ i=(n:ℤ)+1 ∨ i=(n:ℤ)+2)) := by
  refine Prod.ext rfl ?_
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  cases i with
  | negSucc j => exact iff_of_false (by rw [show (view (sparse n [] [])).2 (.negSucc j)=false from allZero_zero 2 allZero_nil j]; decide) (by omega)
  | ofNat j =>
    rw [show Int.ofNat j = (j : ℤ) from rfl]
    cases j with
    | zero =>
      obtain ⟨e,rfl⟩ : ∃ e,n=e+4 := ⟨n-4,by omega⟩
      exact iff_of_false (by change false=true → False;decide) (by omega)
    | succ j =>
      obtain ⟨e,rfl⟩ : ∃ e,n=e+4 := ⟨n-4,by omega⟩
      change (zero (e+1) [true,false,false,true,true,false])[j]?.getD false = true ↔ _
      rw [read_rep]
      have aux (a : ℕ) : ([true,false,false,true,true,false] : Bits)[a]?.getD false=true ↔
          a=0 ∨ a=3 ∨ a=4 := by
        match a with
        | 0 | 1 | 2 | 3 | 4 | 5 => decide
        | a+6 => exact iff_of_false (by change false=true → False;decide) (by omega)
      rw [aux]
      simp only [Bool.false_eq_true,and_false,false_or]
      omega

def packet (k n : ℕ) (r : Bits) :=
  zero (2*k+3) (one (n-2) (false::false::true::false::r))

def launchTime (k n : ℕ) := fillTime (k+1)+(3+2*k)+(n-2+5)

theorem loaded (k : ℕ) (l r : Bits) :
    Go machine (fillTime (k+1)) (ctr l (zero (2*k+1) r)) (ctr l (zig k (true::r))) := by
  have path := ((fill k l (false::r)).plus (carry k _ _)).plus (fill k _ _)
  unfold zero at path
  rw [rep_push] at path
  exact path

theorem dispatch (hn : 4≤n) (k : ℕ) (l r : Bits) :
    Go machine (launchTime k n) (dock l (packet k n r)) (lane n (pad k l) r) := by
  have a := loaded k l (one (n-2) (false::false::true::false::r))
  exact (a.plus (outPath k _ _)).plus (feed k (n-2) 1 l r (by omega))

def alarm (k : ℕ) (r : Bits) := zero (2*k+3) (true::false::false::false::r)
def alarmTime (k : ℕ) := fillTime (k+1)+(3+2*k)+6

theorem alarmStop (k : ℕ) (l r : Bits) :
    Go machine (alarmTime k) (dock l (alarm k r)) (point 1 1 (pad k l) r) := by
  have a := loaded k l (true::false::false::false::r)
  have b : Go machine 6 (R 14 (zig (k+1) (false::l)) (true::true::false::false::false::r))
      (point 1 1 (pad k l) r) := rfl
  exact (a.plus (outPath k _ _)).plus b

theorem alarmExact (k : ℕ) : alarmTime k+4*k+9=24*2^k := by
  have h := fillExact (k+1)
  rw [Nat.pow_succ] at h
  unfold alarmTime
  omega

end TM17.Hatch
#print axioms TM17.Hatch.makeFrame
#print axioms TM17.Hatch.sparseView
#print axioms TM17.Hatch.dispatch
#print axioms TM17.Hatch.alarmStop
#print axioms TM17.Hatch.alarmExact
