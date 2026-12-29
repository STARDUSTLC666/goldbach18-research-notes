import RelayPair
/-! On the A start, two adjacent marks at p and p+1 construct
(p,1) unconditionally. A composite p then launches (p−2,3). -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace TM17.Relay

def twin (p : ℕ) : Config 17 :=
  (0,fun i : ℤ => decide (i = (p:ℤ) ∨ i = (p:ℤ)+1))

def twinTape (p : ℕ) (l r : Bits) : Tape 17 :=
  R 0 (false::false::l) (zero p (true::true::false::false::false::false::r))

theorem twinView (p : ℕ) : view (twinTape p [] []) = twin p := by
  refine Prod.ext rfl ?_
  funext i
  apply Bool.eq_iff_iff.mpr
  unfold twin
  rw [decide_eq_true_eq]
  cases i with
  | negSucc j =>
    exact iff_of_false (by rw [show (view (twinTape p [] [])).2 (.negSucc j)=false
      from allZero_zero 2 allZero_nil j];decide) (by omega)
  | ofNat j =>
    rw [show Int.ofNat j=(j:ℤ) from rfl]
    have aux : (view (twinTape p [] [])).2 (j:ℤ)=
        (zero p [true,true,false,false,false,false])[j]?.getD false := by
      cases j with
      | zero => rfl
      | succ j =>
        change (zero p [true,true,false,false,false,false]).tail[j]?.getD false = _
        rw [List.getElem?_tail]
    rw [aux]
    rw [read_rep]
    have bit (z : ℕ) : ([true,true,false,false,false,false] : Bits)[z]?.getD false=true ↔ z≤1 := by
      match z with
      | 0 | 1 | 2 | 3 | 4 | 5 => decide
      | a+6 => exact iff_of_false (by change false=true → False;decide) (by omega)
    rw [bit]
    simp only [Bool.false_eq_true,and_false,false_or]
    omega

theorem enterOne (p : ℕ) (l r : Bits) :
    Go table (p+6) (twinTape p l r) (pair p 1 l r) := by
  let y := true::true::false::false::false::false::r
  let x := false::false::l
  have a := Go.sweepR (show act table 0 false=some (true,true,0) from rfl) p x y
  have b : Go table 6 (R 0 (one p x) y) (pair p 1 l r) := rfl
  exact a.plus b

theorem twinBoot {p : ℕ} (lo : 2≤p) (bad : ¬p.Prime) :
    run table (twin p) (p+6+leftTime p) = some (view (pair (p-2) 3 [] [])) := by
  rw [←twinView]
  exact iterate_sound ((enterOne p [] []).plus (badLeft lo bad 1 [] [false]))

def seed : Config 17 := (0,fun i : ℤ => decide (i=9 ∨ i=10))

theorem boot : run table seed 399 = some (view (pair 7 3 [] [])) := by
  have g := twinBoot (p:=9) (by decide) (by decide)
  rw [show 9+6+leftTime 9=399 by decide +kernel] at g
  exact g

end TM17.Relay
#print axioms TM17.Relay.twinView
#print axioms TM17.Relay.enterOne
#print axioms TM17.Relay.twinBoot
#print axioms TM17.Relay.boot
