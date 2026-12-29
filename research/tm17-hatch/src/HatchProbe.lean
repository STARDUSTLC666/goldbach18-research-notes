import HatchLive
import HatchCount
/-! Only the first and last cells of the auxiliary composite need be set.
The first successful pair densifies this block at the ordinary scan speed.
The two exact stopping times differ by 50 steps per ordered representation. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace TM17.Hatch
variable {p q j n t i : ℕ} {a b c : Tape 17}

def probe (j : ℕ) (r : Bits) := false::true::zero (j-2) (true::false::r)

theorem probeTo (hj : 2≤j) (l r : Bits) :
    Go machine (j+4) (dock l (probe j r)) (trial (j-2) 0 l r) := by
  obtain ⟨e,rfl⟩ : ∃ e,j=e+2 := ⟨j-2,by omega⟩
  let y := true::false::r
  let x := false::true::false::l
  have a : Go machine 5 (dock l (probe (e+2) r)) (R 13 x (zero e y)) := rfl
  have b := Go.sweepR (show act machine 13 false=some (true,true,13) from rfl) e x y
  have c : Go machine 1 (R 13 (one e x) y) (trial e 0 l r) := rfl
  exact ((a.plus b).plus c).time (by omega)

theorem Stops.shared (h : Stops (view a) t) (x : Go machine i a c) (y : Go machine i b c) :
    Stops (view b) t := by
  have g := iterate_sound x
  have le : i≤t := by
    by_contra! gt
    rw [h.later gt] at g
    contradiction
  obtain ⟨z,path,stop⟩ := h
  refine ⟨z,?_,stop⟩
  rw [show t=i+(t-i) by omega,run_add,g] at path
  rw [show t=i+(t-i) by omega,run_add,iterate_sound y]
  exact path

theorem probeStop (hn : 4≤n) (hj : 2≤j) (bad : ¬j.Prime)
    (k : ℕ) (l r : Bits) :
    Stops (view (lane n (pad k l) (probe j r))) (totalTime n k j) := by
  have h := pointStop (fullRow hn hj bad k l r)
  by_cases yes : Has n
  · obtain ⟨a,b,u,_,_,g⟩ := row hn yes
    have x := (g k l (tag j r)).plus (rightEntry b hj (one (a+1) (false::pad k l)) r)
    have y := (g k l (probe j r)).plus (probeTo hj _ _)
    exact h.shared x y
  obtain ⟨u,_,g⟩ := failure hn yes
  rw [h.unique (pointStop (g k l (tag j r)))]
  exact pointStop (g k l (probe j r))

def five (n j : ℕ) := view (sparse n [] (probe j []))

theorem fiveView (hn : 4≤n) (hj : 2≤j) :
    five n j = (0,fun i : ℤ => decide
      (i=(n:ℤ)-2 ∨ i=(n:ℤ)+1 ∨ i=(n:ℤ)+2 ∨ i=(n:ℤ)+5 ∨ i=(n:ℤ)+(j:ℤ)+4)) := by
  refine Prod.ext rfl ?_
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  cases i with
  | negSucc z =>
    exact iff_of_false (by rw [show (five n j).2 (.negSucc z)=false from
      allZero_zero 2 allZero_nil z];decide) (by omega)
  | ofNat z =>
    rw [show Int.ofNat z = (z : ℤ) from rfl]
    obtain ⟨e,rfl⟩ : ∃ e,n=e+4 := ⟨n-4,by omega⟩
    cases z with
    | zero => exact iff_of_false (by change false=true → False;decide) (by omega)
    | succ z =>
      let y := true::false::false::true::true::false::probe j []
      change (zero (e+1) y)[z]?.getD false = true ↔ _
      rw [read_rep]
      have aux (d : ℕ) : y[d]?.getD false=true ↔ d=0 ∨ d=3 ∨ d=4 ∨ d=7 ∨ d=j+6 := by
        match d with
        | 0 | 1 | 2 | 3 | 4 | 5 | 7 =>
          simp [y,probe]
        | 6 => simp [y,probe,show j≠0 by omega]
        | d+8 =>
          change (zero (j-2) [true,false])[d]?.getD false=true ↔ _
          rw [read_rep]
          have bit (m : ℕ) : ([true,false] : Bits)[m]?.getD false=true ↔ m=0 := by
            match m with
            | 0 | 1 => decide
            | m+2 => exact iff_of_false (by change false=true → False;decide) (by omega)
          rw [bit]
          simp only [Bool.false_eq_true,and_false,false_or]
          omega
      rw [aux]
      simp only [Bool.false_eq_true,and_false,false_or]
      omega


theorem fiveStop (hn : 4≤n) (hj : 2≤j) (bad : ¬j.Prime) :
    Stops (five n j) (totalTime n 0 j+n) := by
  obtain ⟨e,rfl⟩ : ∃ e,n=e+4 := ⟨n-4,by omega⟩
  let x := lane (e+4) (pad 0 []) (probe j [])
  let y := L (k:=17) 6 x.left (true::x.right)
  have a : Go machine 1 x y := rfl
  have b := sparseStart hn (by decide : 0<1) a
  have h := probeStop hn hj bad 0 [] []
  have pos : 1≤totalTime (e+4) 0 j := by
    by_contra! np
    have g := h.later np
    rw [iterate_sound a] at g
    contradiction
  obtain ⟨z,path,stop⟩ := h
  refine ⟨z,?_,stop⟩
  generalize totalTime (e+4) 0 j = m at *
  rw [show m=1+(m-1) by omega,run_add,iterate_sound a] at path
  unfold five
  rw [show m+(e+4)=1+(e+4)+(m-1) by omega,run_add,iterate_sound b]
  exact path

theorem fiveTimes (hn : 4≤n) :
    ∃ t, Stops (five n 4) t ∧ Stops (five n 6) (t+50*count n) := by
  refine ⟨_,fiveStop hn (by decide : 2≤4) (by decide),?_⟩
  have g := fiveStop hn (by decide : 2≤6) (by decide)
  rw [difference,show totalTime n 0 4+50*count n+n=totalTime n 0 4+n+50*count n by omega] at g
  exact g

theorem fiveExact (hn : 4≤n) (a : Stops (five n 4) t) (b : Stops (five n 6) i) :
    i=t+50*count n ∧ (t<i ↔ Has n) := by
  obtain ⟨s,x,y⟩ := fiveTimes hn
  rw [a.unique x,b.unique y]
  exact ⟨rfl,by rw [←countPos hn];omega⟩

end TM17.Hatch
#print axioms TM17.Hatch.probeStop
#print axioms TM17.Hatch.fiveView
#print axioms TM17.Hatch.fiveTimes
#print axioms TM17.Hatch.fiveExact
