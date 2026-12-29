import ForkTables
/-! A three-row run with the correct change in the target sum,
followed by a failure to restart at the first candidate. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
namespace TM17.Fork

section Trace
variable {k : ℕ} {j : Labels k} {m : Machine k} (w : Rules j m)
variable (l r : Bits)
include w

theorem firstStep : Go m 127 (pair j 3 3 l (zero 6 r)) (pair j 4 4 l (zero 4 r)) :=
  (success w (p:=3) (q:=3) (by decide) (by decide) (by decide) l (zero 4 r)).time (by decide +kernel)

theorem eight : Go m 176 (pair j 3 3 l (zero 6 r)) (pair j 5 3 l (zero 4 r)) := by
  have a := leftBad w (p:=4) (q:=4) (by decide) (by decide) (by decide) l (zero 4 r)
  exact ((firstStep w l r).plus a).time (by decide +kernel)

theorem ten : Go m 502 (pair j 3 3 l (zero 6 r)) (pair j 7 3 l (zero 2 r)) := by
  have a := success w (p:=5) (q:=3) (by decide) (by decide) (by decide) l (zero 2 r)
  have b := leftBad w (p:=6) (q:=4) (by decide) (by decide) (by decide) l (zero 2 r)
  exact (((eight w l r).plus a).plus b).time (by decide +kernel)

theorem twelve : Go m 1098 (pair j 3 3 l (zero 6 r)) (pair j 9 3 l r) := by
  have a := success w (p:=7) (q:=3) (by decide) (by decide) (by decide) l r
  have b := leftBad w (p:=8) (q:=4) (by decide) (by decide) (by decide) l r
  exact (((ten w l r).plus a).plus b).time (by decide +kernel)

theorem over : Go m 1786 (pair j 3 3 l (zero 6 r)) (pair j 11 1 l r) := by
  have a := leftBad w (p:=9) (q:=3) (by decide) (by decide) (by decide) l r
  have b := leftBad w (p:=10) (q:=2) (by decide) (by decide) (by decide) l r
  exact (((twelve w l r).plus a).plus b).time (by decide +kernel)

end Trace

def seed : Config 17 := view (pair j17 3 3 [] (zero 6 []))

theorem stops : HaltAt table17 seed 2824 := by
  have g := (over rules17 [] []).plus (end17 (p:=11) (by decide) [] [])
  exact ⟨_,iterate_sound (g.time (m:=2824) (by decide)),rfl⟩

theorem live16 (t : ℕ) :
    run table16 (view (pair j16 3 3 [] (zero 6 []))) t ≠ none := by
  have g := iterate_sound ((over rules16 [] []).plus (loop16 (p:=11) (by decide) [] [] t))
  intro h
  let a := 1786+(Split.testTime 11+3+2*t)
  rw [show 1786+(Split.testTime 11+3+2*t)=t+(a-t) by unfold a;omega,
      run_add,h] at g
  contradiction

theorem missed : Has 12 ∧ HaltAt table17 seed 2824 :=
  ⟨⟨5,7,by decide,by decide,rfl⟩,stops⟩

theorem freshTwelve :
    Go table17 (time 2 10 3 + successCost 5 7)
      (pair j17 2 10 [] [false,false]) (pair j17 6 8 [] []) := by
  have no : Miss 2 10 3 := by
    intro i hi
    have d : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases d with rfl|rfl|rfl <;> unfold Hit <;> decide
  have g := traverse rules17 le_rfl (by decide) no [] [false,false]
  exact g.plus (success rules17 (p:=5) (q:=7) (by decide) (by decide) (by decide) [] [])

end TM17.Fork
#print axioms TM17.Fork.eight
#print axioms TM17.Fork.ten
#print axioms TM17.Fork.twelve
#print axioms TM17.Fork.over
#print axioms TM17.Fork.missed
#print axioms TM17.Fork.live16
#print axioms TM17.Fork.freshTwelve
