import Variants56
import ExactEnd56
/-! A certificate of the exact terminal time for the alt reader. -/
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
namespace Goldbach18.Port56Tail
open Port56
abbrev alt := board (model 2)

private theorem pairStep {p q u v t : ℕ} {r : Bits} (clear : AllZero r)
    (h : Go alt t (pairTape 14 p q [false] [false,false])
      (pairTape 14 u v [false] r)) :
    run alt (pair 14 p q) t=some (pair 14 u v) := by
  have a := iterate_sound h
  rwa [view_pairTape (allZero_cons allZero_nil) (allZero_cons (allZero_cons allZero_nil)),
    view_pairTape (allZero_cons allZero_nil) clear] at a

private theorem link {x y z : Config 18} {t u : ℕ} (a : run alt x t=some y)
    (b : run alt y u=some z) : run alt x (t+u)=some z := by
  rw [run_add,a]
  exact b

private theorem part0 : run alt (pair 14 2 2) 36=some (pair 14 4 2) :=
  pairStep allZero_nil rfl
private theorem part1 : run alt (pair 14 4 2) 26=some (pair 14 3 3) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part2 : run alt (pair 14 3 3) 44=some (pair 14 6 2) :=
  pairStep allZero_nil rfl
private theorem part3 : run alt (pair 14 6 2) 34=some (pair 14 5 3) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part4 : run alt (pair 14 5 3) 52=some (pair 14 8 2) :=
  pairStep allZero_nil rfl
private theorem part5 : run alt (pair 14 8 2) 42=some (pair 14 7 3) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part6 : run alt (pair 14 7 3) 60=some (pair 14 10 2) :=
  pairStep allZero_nil rfl
private theorem part7 : run alt (pair 14 10 2) 68=some (pair 14 12 2) :=
  pairStep allZero_nil rfl
private theorem part8 : run alt (pair 14 12 2) 76=some (pair 14 14 2) :=
  pairStep allZero_nil rfl
private theorem part9 : run alt (pair 14 14 2) 66=some (pair 14 13 3) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part10 : run alt (pair 14 13 3) 62=some (pair 14 12 4) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part11 : run alt (pair 14 12 4) 70=some (pair 14 11 5) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part12 : run alt (pair 14 11 5) 54=some (pair 14 10 6) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part13 : run alt (pair 14 10 6) 66=some (pair 14 9 7) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part14 : run alt (pair 14 9 7) 46=some (pair 14 8 8) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part15 : run alt (pair 14 8 8) 42=some (pair 14 7 9) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part16 : run alt (pair 14 7 9) 60=some (pair 14 6 10) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part17 : run alt (pair 14 6 10) 34=some (pair 14 5 11) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part18 : run alt (pair 14 5 11) 56=some (pair 14 4 12) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part19 : run alt (pair 14 4 12) 26=some (pair 14 3 13) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part20 : run alt (pair 14 3 13) 52=some (pair 14 2 14) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part21 : run alt (pair 14 2 14) 50=some (pair 14 1 15) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
theorem at1160 : run alt (blank 5) 1160=some (output 17 16) := by
  have s0 := (eight 2 (.inl rfl)).2.2
  have s1 := link s0 part0
  have s2 := link s1 part1
  have s3 := link s2 part2
  have s4 := link s3 part3
  have s5 := link s4 part4
  have s6 := link s5 part5
  have s7 := link s6 part6
  have s8 := link s7 part7
  have s9 := link s8 part8
  have s10 := link s9 part9
  have s11 := link s10 part10
  have s12 := link s11 part11
  have s13 := link s12 part12
  have s14 := link s13 part13
  have s15 := link s14 part14
  have s16 := link s15 part15
  have s17 := link s16 part16
  have s18 := link s17 part17
  have s19 := link s18 part18
  have s20 := link s19 part19
  have s21 := link s20 part20
  have s22 := link s21 part21
  exact link s22 (unit (model 2) 15)

theorem exactly1160 (t : ℕ) :
    run alt (blank 5) t=some (output 17 16) ↔ t=1160 := by
  constructor
  · intro e
    obtain ⟨a,g,_⟩ := Cross49.after (halt (model 2) 16) at1160 e
    obtain ⟨b,h,_⟩ := Cross49.after (halt (model 2) 16) e at1160
    omega
  rintro rfl
  exact at1160

end Goldbach18.Port56Tail
#print axioms Goldbach18.Port56Tail.at1160
#print axioms Goldbach18.Port56Tail.exactly1160
