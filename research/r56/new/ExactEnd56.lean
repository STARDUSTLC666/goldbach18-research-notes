import Terminal56
/-! A certificate of the exact terminal time for the finite reader. -/
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
namespace Goldbach18.Port56

private theorem pairStep {p q u v t : ℕ} {r : Bits} (clear : AllZero r)
    (h : Go finite t (pairTape 14 p q [false] [false,false])
      (pairTape 14 u v [false] r)) :
    run finite (pair 14 p q) t=some (pair 14 u v) := by
  have a := iterate_sound h
  rwa [view_pairTape (allZero_cons allZero_nil) (allZero_cons (allZero_cons allZero_nil)),
    view_pairTape (allZero_cons allZero_nil) clear] at a

private theorem link {x y z : Config 18} {t u : ℕ} (a : run finite x t=some y)
    (b : run finite y u=some z) : run finite x (t+u)=some z := by
  rw [run_add,a]
  exact b

private theorem part0 : run finite (pair 14 2 2) 36=some (pair 14 4 2) :=
  pairStep allZero_nil rfl
private theorem part1 : run finite (pair 14 4 2) 26=some (pair 14 3 3) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part2 : run finite (pair 14 3 3) 44=some (pair 14 6 2) :=
  pairStep allZero_nil rfl
private theorem part3 : run finite (pair 14 6 2) 34=some (pair 14 5 3) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part4 : run finite (pair 14 5 3) 52=some (pair 14 8 2) :=
  pairStep allZero_nil rfl
private theorem part5 : run finite (pair 14 8 2) 42=some (pair 14 7 3) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part6 : run finite (pair 14 7 3) 60=some (pair 14 10 2) :=
  pairStep allZero_nil rfl
private theorem part7 : run finite (pair 14 10 2) 50=some (pair 14 9 3) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part8 : run finite (pair 14 9 3) 46=some (pair 14 8 4) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part9 : run finite (pair 14 8 4) 42=some (pair 14 7 5) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part10 : run finite (pair 14 7 5) 68=some (pair 14 12 2) :=
  pairStep allZero_nil rfl
private theorem part11 : run finite (pair 14 12 2) 58=some (pair 14 11 3) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part12 : run finite (pair 14 11 3) 54=some (pair 14 10 4) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part13 : run finite (pair 14 10 4) 50=some (pair 14 9 5) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part14 : run finite (pair 14 9 5) 46=some (pair 14 8 6) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part15 : run finite (pair 14 8 6) 42=some (pair 14 7 7) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part16 : run finite (pair 14 7 7) 76=some (pair 14 14 2) :=
  pairStep allZero_nil rfl
private theorem part17 : run finite (pair 14 14 2) 66=some (pair 14 13 3) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part18 : run finite (pair 14 13 3) 62=some (pair 14 12 4) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part19 : run finite (pair 14 12 4) 58=some (pair 14 11 5) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part20 : run finite (pair 14 11 5) 54=some (pair 14 10 6) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part21 : run finite (pair 14 10 6) 50=some (pair 14 9 7) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part22 : run finite (pair 14 9 7) 46=some (pair 14 8 8) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part23 : run finite (pair 14 8 8) 42=some (pair 14 7 9) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part24 : run finite (pair 14 7 9) 60=some (pair 14 6 10) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part25 : run finite (pair 14 6 10) 34=some (pair 14 5 11) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part26 : run finite (pair 14 5 11) 56=some (pair 14 4 12) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part27 : run finite (pair 14 4 12) 26=some (pair 14 3 13) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part28 : run finite (pair 14 3 13) 52=some (pair 14 2 14) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part29 : run finite (pair 14 2 14) 50=some (pair 14 1 15) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
theorem at1520 : run finite (blank 5) 1520=some (output 17 16) := by
  have s0 := launch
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
  have s23 := link s22 part22
  have s24 := link s23 part23
  have s25 := link s24 part24
  have s26 := link s25 part25
  have s27 := link s26 part26
  have s28 := link s27 part27
  have s29 := link s28 part28
  have s30 := link s29 part29
  exact link s30 (unit finiteRows 15)

theorem exactly1520 (t : ℕ) :
    run finite (blank 5) t=some (output 17 16) ↔ t=1520 := by
  constructor
  · intro e
    obtain ⟨a,g,_⟩ := Cross49.after (halt finiteRows 16) at1520 e
    obtain ⟨b,h,_⟩ := Cross49.after (halt finiteRows 16) e at1520
    omega
  rintro rfl
  exact at1520

end Goldbach18.Port56
#print axioms Goldbach18.Port56.at1520
#print axioms Goldbach18.Port56.exactly1520
