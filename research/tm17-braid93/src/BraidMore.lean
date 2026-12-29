import BraidBlank
/-! Additional certified rows of the same blank computation.
Exact full-tape checks of controller intervals alternate with
a mathematical proof of every trial interval, including the shortened
tests of 36 and 50. All elapsed times count individual machine moves. -/
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 12000
namespace TM17.Braid.Further
open Split (trialCost)
local notation "M" => table launchWord

theorem extendPath {x y : Tape 17} {a b n : ℕ}
    (h : run M (blank 0) a=some (view x)) (g : Go M b x y) (e : n=a+b) :
    run M (blank 0) n=some (view y) := by
  rw [e,run_add,h]
  exact iterate_sound g

theorem skip (e t a n : ℕ) (l r : Bits)
    (h : a+1 ∣ e+t+2 ∧ a≤e ∧ (∀ k : Fin (e+2), a+1<k.val → ¬ k.val ∣ e+t+2)
      ∧ trialCost e t=n) :
    Go M n (TwigColor.trial code labels e t l r) (gate (e+t+2) a l r) := by
  obtain ⟨b,⟨dvd,le,maximal⟩,g⟩ := TwigColor.bounded (rules launchWord) e t (e+t+2) rfl l r
  have eq : a=b := by
    rcases Nat.lt_trichotomy a b with less|same|greater
    · exact (h.2.2.1 ⟨b+1,by omega⟩ (show a+1<b+1 by omega) dvd).elim
    · exact same
    · exact (maximal (a+1) (by omega) (by have := h.2.1;omega) h.1).elim
  subst b
  exact g.time h.2.2.2

def state22 := tag 19 3 [] (zero 28 [])
theorem restart : run M (blank 0) 22677=some (view state22) := by
  rw [Blank.accepted]
  apply congrArg some
  apply Prod.ext
  · rfl
  funext i
  cases i with
  | ofNat j =>
    cases j with
    | zero => rfl
    | succ j => cases j with
      | zero => rfl
      | succ j => exact (allZero_zero 28 allZero_nil j).symm
  | negSucc j => rfl

def c22727 : Tape 17 := TwigColor.trial code labels 16 0 (zero 1 []) (one 5 (zero 1 (one 1 (zero 28 []))))
theorem e22727 : Go M 50 state22 c22727 := by
  unfold Go
  decide +kernel

def c24039 : Tape 17 := gate (16+0+2) 8 (zero 1 []) (one 5 (zero 1 (one 1 (zero 28 []))))
theorem e24039 : Go M 1312 c22727 c24039 :=
  skip 16 0 8 1312 (zero 1 []) (one 5 (zero 1 (one 1 (zero 28 [])))) (by decide +kernel)

def c24092 : Tape 17 := TwigColor.trial code labels 15 0 (zero 1 []) (one 6 (zero 1 (one 1 (zero 28 []))))
theorem e24092 : Go M 53 c24039 c24092 := by
  unfold Go
  decide +kernel

def c27528 : Tape 17 := gate (15+0+2) 0 (zero 1 []) (one 6 (zero 1 (one 1 (zero 28 []))))
theorem e27528 : Go M 3436 c24092 c27528 :=
  skip 15 0 0 3436 (zero 1 []) (one 6 (zero 1 (one 1 (zero 28 [])))) (by decide +kernel)

def c27813 : Tape 17 := TwigColor.trial code labels 14 0 (zero 1 []) (one 10 (zero 1 (one 1 (zero 25 []))))
theorem e27813 : Go M 285 c27528 c27813 := by
  unfold Go
  decide +kernel

def c28766 : Tape 17 := gate (14+0+2) 7 (zero 1 []) (one 10 (zero 1 (one 1 (zero 25 []))))
theorem e28766 : Go M 953 c27813 c28766 :=
  skip 14 0 7 953 (zero 1 []) (one 10 (zero 1 (one 1 (zero 25 [])))) (by decide +kernel)

def c28814 : Tape 17 := TwigColor.trial code labels 13 0 (zero 1 []) (one 11 (zero 1 (one 1 (zero 25 []))))
theorem e28814 : Go M 48 c28766 c28814 := by
  unfold Go
  decide +kernel

def c30126 : Tape 17 := gate (13+0+2) 4 (zero 1 []) (one 11 (zero 1 (one 1 (zero 25 []))))
theorem e30126 : Go M 1312 c28814 c30126 :=
  skip 13 0 4 1312 (zero 1 []) (one 11 (zero 1 (one 1 (zero 25 [])))) (by decide +kernel)

def c30169 : Tape 17 := TwigColor.trial code labels 12 0 (zero 1 []) (one 12 (zero 1 (one 1 (zero 25 []))))
theorem e30169 : Go M 43 c30126 c30169 := by
  unfold Go
  decide +kernel

def c30835 : Tape 17 := gate (12+0+2) 6 (zero 1 []) (one 12 (zero 1 (one 1 (zero 25 []))))
theorem e30835 : Go M 666 c30169 c30835 :=
  skip 12 0 6 666 (zero 1 []) (one 12 (zero 1 (one 1 (zero 25 [])))) (by decide +kernel)

def c30878 : Tape 17 := TwigColor.trial code labels 11 0 (zero 1 []) (one 13 (zero 1 (one 1 (zero 25 []))))
theorem e30878 : Go M 43 c30835 c30878 := by
  unfold Go
  decide +kernel

def c32514 : Tape 17 := gate (11+0+2) 0 (zero 1 []) (one 13 (zero 1 (one 1 (zero 25 []))))
theorem e32514 : Go M 1636 c30878 c32514 :=
  skip 11 0 0 1636 (zero 1 []) (one 13 (zero 1 (one 1 (zero 25 [])))) (by decide +kernel)

def c33508 : Tape 17 := TwigColor.trial code labels 9 0 (zero 1 []) (one 14 (zero 1 (one 2 (zero 25 []))))
theorem e33508 : Go M 994 c32514 c33508 := by
  unfold Go
  decide +kernel

def c34542 : Tape 17 := gate (9+0+2) 0 (zero 1 []) (one 14 (zero 1 (one 2 (zero 25 []))))
theorem e34542 : Go M 1034 c33508 c34542 :=
  skip 9 0 0 1034 (zero 1 []) (one 14 (zero 1 (one 2 (zero 25 [])))) (by decide +kernel)

theorem g34542 : Go M 11865 state22 c34542 :=
  (((((((((((((e22727.plus e24039).plus e24092).plus e27528).plus e27813).plus e28766).plus e28814).plus e30126).plus e30169).plus e30835).plus e30878).plus e32514).plus e33508).plus e34542).time (by decide +kernel)
theorem p34542 : run M (blank 0) 34542=some (view c34542) :=
  extendPath restart g34542 (by decide)

def c34557 : Tape 17 := TwigColor.trial code labels 11 0 (one 12 (zero 2 [])) (one 2 (zero 25 []))
theorem e34557 : Go M 15 c34542 c34557 := by
  unfold Go
  decide +kernel

def c36193 : Tape 17 := gate (11+0+2) 0 (one 12 (zero 2 [])) (one 2 (zero 25 []))
theorem e36193 : Go M 1636 c34557 c36193 :=
  skip 11 0 0 1636 (one 12 (zero 2 [])) (one 2 (zero 25 [])) (by decide +kernel)

def c37454 : Tape 17 := TwigColor.trial code labels 14 0 (one 8 (zero 2 [])) (one 3 (zero 1 (one 3 (zero 1 (one 1 (zero 19 []))))))
theorem e37454 : Go M 1261 c36193 c37454 := by
  unfold Go
  decide +kernel

def c38407 : Tape 17 := gate (14+0+2) 7 (one 8 (zero 2 [])) (one 3 (zero 1 (one 3 (zero 1 (one 1 (zero 19 []))))))
theorem e38407 : Go M 953 c37454 c38407 :=
  skip 14 0 7 953 (one 8 (zero 2 [])) (one 3 (zero 1 (one 3 (zero 1 (one 1 (zero 19 [])))))) (by decide +kernel)

def c38701 : Tape 17 := TwigColor.trial code labels 15 0 (one 6 (zero 2 [])) (one 4 (zero 1 (one 3 (zero 1 (one 1 (zero 19 []))))))
theorem e38701 : Go M 294 c38407 c38701 := by
  unfold Go
  decide +kernel

def c42137 : Tape 17 := gate (15+0+2) 0 (one 6 (zero 2 [])) (one 4 (zero 1 (one 3 (zero 1 (one 1 (zero 19 []))))))
theorem e42137 : Go M 3436 c38701 c42137 :=
  skip 15 0 0 3436 (one 6 (zero 2 [])) (one 4 (zero 1 (one 3 (zero 1 (one 1 (zero 19 [])))))) (by decide +kernel)

def c42378 : Tape 17 := TwigColor.trial code labels 16 0 (one 4 (zero 2 [])) (one 4 (zero 1 (one 7 (zero 1 (one 1 (zero 16 []))))))
theorem e42378 : Go M 241 c42137 c42378 := by
  unfold Go
  decide +kernel

def c43690 : Tape 17 := gate (16+0+2) 8 (one 4 (zero 2 [])) (one 4 (zero 1 (one 7 (zero 1 (one 1 (zero 16 []))))))
theorem e43690 : Go M 1312 c42378 c43690 :=
  skip 16 0 8 1312 (one 4 (zero 2 [])) (one 4 (zero 1 (one 7 (zero 1 (one 1 (zero 16 [])))))) (by decide +kernel)

def c43763 : Tape 17 := TwigColor.trial code labels 16 0 (one 3 (zero 2 [])) (one 5 (zero 1 (one 7 (zero 1 (one 1 (zero 16 []))))))
theorem e43763 : Go M 73 c43690 c43763 := by
  unfold Go
  decide +kernel

def c45075 : Tape 17 := gate (16+0+2) 8 (one 3 (zero 2 [])) (one 5 (zero 1 (one 7 (zero 1 (one 1 (zero 16 []))))))
theorem e45075 : Go M 1312 c43763 c45075 :=
  skip 16 0 8 1312 (one 3 (zero 2 [])) (one 5 (zero 1 (one 7 (zero 1 (one 1 (zero 16 [])))))) (by decide +kernel)

def c45369 : Tape 17 := TwigColor.trial code labels 12 22 (zero 1 []) (one 1 (zero 16 []))
theorem e45369 : Go M 294 c45075 c45369 := by
  unfold Go
  decide +kernel

def c47366 : Tape 17 := gate (12+22+2) 11 (zero 1 []) (one 1 (zero 16 []))
theorem e47366 : Go M 1997 c45369 c47366 :=
  skip 12 22 11 1997 (zero 1 []) (one 1 (zero 16 [])) (by decide +kernel)

def c47458 : Tape 17 := TwigColor.trial code labels 33 0 (zero 1 []) (one 2 (zero 16 []))
theorem e47458 : Go M 92 c47366 c47458 := by
  unfold Go
  decide +kernel

def c66186 : Tape 17 := gate (33+0+2) 6 (zero 1 []) (one 2 (zero 16 []))
theorem e66186 : Go M 18728 c47458 c66186 :=
  skip 33 0 6 18728 (zero 1 []) (one 2 (zero 16 [])) (by decide +kernel)

theorem g66186 : Go M 31644 c34542 c66186 :=
  (((((((((((((e34557.plus e36193).plus e37454).plus e38407).plus e38701).plus e42137).plus e42378).plus e43690).plus e43763).plus e45075).plus e45369).plus e47366).plus e47458).plus e66186).time (by decide +kernel)
theorem p66186 : run M (blank 0) 66186=some (view c66186) :=
  extendPath p34542 g66186 (by decide)

def c66199 : Tape 17 := pair 34 2 [] (zero 14 [])
theorem e66199 : Go M 13 c66186 c66199 := by
  unfold Go
  decide +kernel

theorem g66199 : Go M 13 c66186 c66199 :=
  e66199.time (by decide +kernel)
theorem p66199 : run M (blank 0) 66199=some (view c66199) :=
  extendPath p66186 g66199 (by decide)

def c66271 : Tape 17 := TwigColor.trial code labels 32 0 (zero 1 []) (one 3 (zero 16 []))
theorem e66271 : Go M 72 c66199 c66271 := by
  unfold Go
  decide +kernel

def c74007 : Tape 17 := gate (32+0+2) 16 (zero 1 []) (one 3 (zero 16 []))
theorem e74007 : Go M 7736 c66271 c74007 :=
  skip 32 0 16 7736 (zero 1 []) (one 3 (zero 16 [])) (by decide +kernel)

def c74030 : Tape 17 := pair 33 3 [] (zero 14 [])
theorem e74030 : Go M 23 c74007 c74030 := by
  unfold Go
  decide +kernel

theorem g74030 : Go M 7831 c66199 c74030 :=
  ((e66271.plus e74007).plus e74030).time (by decide +kernel)
theorem p74030 : run M (blank 0) 74030=some (view c74030) :=
  extendPath p66199 g74030 (by decide)

def c74100 : Tape 17 := TwigColor.trial code labels 31 0 (zero 1 []) (one 4 (zero 16 []))
theorem e74100 : Go M 70 c74030 c74100 := by
  unfold Go
  decide +kernel

def c85630 : Tape 17 := gate (31+0+2) 10 (zero 1 []) (one 4 (zero 16 []))
theorem e85630 : Go M 11530 c74100 c85630 :=
  skip 31 0 10 11530 (zero 1 []) (one 4 (zero 16 [])) (by decide +kernel)

def c85647 : Tape 17 := pair 32 4 [] (zero 14 [])
theorem e85647 : Go M 17 c85630 c85647 := by
  unfold Go
  decide +kernel

theorem g85647 : Go M 11617 c74030 c85647 :=
  ((e74100.plus e85630).plus e85647).time (by decide +kernel)
theorem p85647 : run M (blank 0) 85647=some (view c85647) :=
  extendPath p74030 g85647 (by decide)

def c85715 : Tape 17 := TwigColor.trial code labels 30 0 (zero 1 []) (one 5 (zero 16 []))
theorem e85715 : Go M 68 c85647 c85715 := by
  unfold Go
  decide +kernel

def c92228 : Tape 17 := gate (30+0+2) 15 (zero 1 []) (one 5 (zero 16 []))
theorem e92228 : Go M 6513 c85715 c92228 :=
  skip 30 0 15 6513 (zero 1 []) (one 5 (zero 16 [])) (by decide +kernel)

def c92250 : Tape 17 := pair 31 5 [] (zero 14 [])
theorem e92250 : Go M 22 c92228 c92250 := by
  unfold Go
  decide +kernel

theorem g92250 : Go M 6603 c85647 c92250 :=
  ((e85715.plus e92228).plus e92250).time (by decide +kernel)
theorem p92250 : run M (blank 0) 92250=some (view c92250) :=
  extendPath p85647 g92250 (by decide)

def c92316 : Tape 17 := TwigColor.trial code labels 29 0 (zero 1 []) (one 6 (zero 16 []))
theorem e92316 : Go M 66 c92250 c92316 := by
  unfold Go
  decide +kernel

def c111126 : Tape 17 := gate (29+0+2) 0 (zero 1 []) (one 6 (zero 16 []))
theorem e111126 : Go M 18810 c92316 c111126 :=
  skip 29 0 0 18810 (zero 1 []) (one 6 (zero 16 [])) (by decide +kernel)

def c111259 : Tape 17 := tag 31 5 [] (zero 14 [])
theorem e111259 : Go M 133 c111126 c111259 := by
  unfold Go
  decide +kernel

theorem g111259 : Go M 19009 c92250 c111259 :=
  ((e92316.plus e111126).plus e111259).time (by decide +kernel)
theorem p111259 : run M (blank 0) 111259=some (view c111259) :=
  extendPath p92250 g111259 (by decide)

end TM17.Braid.Further
#print axioms TM17.Braid.Further.p111259
