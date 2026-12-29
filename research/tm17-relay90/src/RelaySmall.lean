import RelaySeed
/-! Alternative short inputs. Four marks suffice for (3,3) or (5,3).
Three marks suffice for (3,5). The latter uses the test with right
argument 1 and a surviving final mark. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace TM17.Relay

def strip (p z : ℕ) (l r : Bits) : Tape 17 :=
  R 0 (false::false::l) (zero p (true::true::false::false::one z (false::false::r)))

def extra (p : ℕ) (l r : Bits) : Tape 17 :=
  R 0 (false::false::l) (zero p (true::true::false::false::false::true::false::false::r))

theorem enterMany (p z : ℕ) (l r : Bits) :
    Go table (p+6) (strip p z l r) (pair p (z+1) l r) := by
  let y := true::true::false::false::one z (false::false::r)
  let x := false::false::l
  have a := Go.sweepR (show act table 0 false=some (true,true,0) from rfl) p x y
  have b : Go table 6 (R 0 (one p x) y) (pair p (z+1) l r) := rfl
  exact a.plus b

theorem enterThree (p : ℕ) (l r : Bits) :
    Go table (p+6) (extra p l r) (triple p 1 0 l r) := by
  let y := true::true::false::false::false::true::false::false::r
  let x := false::false::l
  have a := Go.sweepR (show act table 0 false=some (true,true,0) from rfl) p x y
  have b : Go table 6 (R 0 (one p x) y) (triple p 1 0 l r) := rfl
  exact a.plus b

theorem enterFive {p : ℕ} (hp : p.Prime) (l r : Bits) :
    Go table (p+6+leftCost p+25) (extra p l r) (pair (p-2) 5 l r) := by
  have a := left hp.two_le l (field 1 (field 0 (false::r)))
  rw [(test hp.two_le l r).1.zero.mpr hp] at a
  have b : Go table 12 (gate p 0 (false::l) (field 1 (field 0 (false::r))))
      (gate 3 1 (back p l) (false::r)) := rfl
  have c := lastShift hp.two_le (q:=3) (a:=1) (by decide) (by decide) l r
  exact ((enterThree p l r).plus a).plus (b.plus c)

def four (p : ℕ) : Config 17 := (0,fun i : ℤ =>
  decide (i=(p:ℤ) ∨ i=(p:ℤ)+1 ∨ i=(p:ℤ)+4 ∨ i=(p:ℤ)+5))

def three (p : ℕ) : Config 17 := (0,fun i : ℤ =>
  decide (i=(p:ℤ) ∨ i=(p:ℤ)+1 ∨ i=(p:ℤ)+5))

theorem stripView (p : ℕ) : view (strip p 2 [] []) = four p := by
  refine Prod.ext rfl ?_
  funext i
  apply Bool.eq_iff_iff.mpr
  unfold four
  rw [decide_eq_true_eq]
  cases i with
  | negSucc j =>
    exact iff_of_false (by rw [show (view (strip p 2 [] [])).2 (.negSucc j)=false
      from allZero_zero 2 allZero_nil j];decide) (by omega)
  | ofNat j =>
    rw [show Int.ofNat j=(j:ℤ) from rfl]
    let w : Bits := [true,true,false,false,true,true,false,false]
    have aux : (view (strip p 2 [] [])).2 (j:ℤ)=
        (zero p w)[j]?.getD false := by
      cases j with
      | zero => rfl
      | succ j =>
        change (zero p w).tail[j]?.getD false = _
        rw [List.getElem?_tail]
    rw [aux,read_rep]
    have bit (z : ℕ) : w[z]?.getD false=true ↔ z=0 ∨ z=1 ∨ z=4 ∨ z=5 := by
      match z with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
      | a+8 => exact iff_of_false (by change false=true → False;decide) (by omega)
    rw [bit]
    simp only [Bool.false_eq_true,and_false,false_or]
    omega

theorem extraView (p : ℕ) : view (extra p [] []) = three p := by
  refine Prod.ext rfl ?_
  funext i
  apply Bool.eq_iff_iff.mpr
  unfold three
  rw [decide_eq_true_eq]
  cases i with
  | negSucc j =>
    exact iff_of_false (by rw [show (view (extra p [] [])).2 (.negSucc j)=false
      from allZero_zero 2 allZero_nil j];decide) (by omega)
  | ofNat j =>
    rw [show Int.ofNat j=(j:ℤ) from rfl]
    let w : Bits := [true,true,false,false,false,true,false,false]
    have aux : (view (extra p [] [])).2 (j:ℤ)=
        (zero p w)[j]?.getD false := by
      cases j with
      | zero => rfl
      | succ j =>
        change (zero p w).tail[j]?.getD false = _
        rw [List.getElem?_tail]
    rw [aux,read_rep]
    have bit (z : ℕ) : w[z]?.getD false=true ↔ z=0 ∨ z=1 ∨ z=5 := by
      match z with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
      | a+8 => exact iff_of_false (by change false=true → False;decide) (by omega)
    rw [bit]
    simp only [Bool.false_eq_true,and_false,false_or]
    omega

theorem fromFour (p : ℕ) :
    run table (four p) (p+6) = some (view (pair p 3 [] [])) := by
  rw [←stripView]
  exact iterate_sound (enterMany p 2 [] [])

theorem fromThree {p : ℕ} (hp : p.Prime) :
    run table (three p) (p+6+leftCost p+25) = some (view (pair (p-2) 5 [] [])) := by
  rw [←extraView]
  exact iterate_sound (enterFive hp [] [])

theorem six : run table (four 3) 9 = some (view (pair 3 3 [] [])) := fromFour 3
theorem eight : run table (four 5) 11 = some (view (pair 5 3 [] [])) := fromFour 5
theorem shortEight : run table (three 5) 177 = some (view (pair 3 5 [] [])) := by
  have h := fromThree (p:=5) (by decide)
  rw [show 5+6+leftCost 5+25=177 by decide +kernel] at h
  exact h

end TM17.Relay
#print axioms TM17.Relay.fromThree
#print axioms TM17.Relay.fromFour
#print axioms TM17.Relay.six
#print axioms TM17.Relay.eight
#print axioms TM17.Relay.shortEight
