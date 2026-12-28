import BootRec59
/-! Finite certificate for the unique time of terminal output on the blank tape. -/
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000
namespace Goldbach18.Port56.Restore59

private theorem part0 : run tm (pair 14 2 2) 36=some (pair 14 4 2) :=
  pairStep allZero_nil rfl
private theorem part1 : run tm (pair 14 4 2) 26=some (pair 14 3 3) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part2 : run tm (pair 14 3 3) 48=some (pair 14 6 2) :=
  pairStep allZero_nil rfl
private theorem part3 : run tm (pair 14 6 2) 34=some (pair 14 5 3) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part4 : run tm (pair 14 5 3) 62=some (pair 14 8 2) :=
  pairStep allZero_nil rfl
private theorem part5 : run tm (pair 14 8 2) 42=some (pair 14 7 3) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part6 : run tm (pair 14 7 3) 80=some (pair 14 10 2) :=
  pairStep allZero_nil rfl
private theorem part7 : run tm (pair 14 10 2) 50=some (pair 14 9 3) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part8 : run tm (pair 14 9 3) 60=some (pair 14 8 4) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part9 : run tm (pair 14 8 4) 42=some (pair 14 7 5) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part10 : run tm (pair 14 7 5) 94=some (pair 14 12 2) :=
  pairStep allZero_nil rfl
private theorem part11 : run tm (pair 14 12 2) 58=some (pair 14 11 3) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part12 : run tm (pair 14 11 3) 86=some (pair 14 10 4) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part13 : run tm (pair 14 10 4) 50=some (pair 14 9 5) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part14 : run tm (pair 14 9 5) 60=some (pair 14 8 6) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part15 : run tm (pair 14 8 6) 42=some (pair 14 7 7) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part16 : run tm (pair 14 7 7) 112=some (pair 14 14 2) :=
  pairStep allZero_nil rfl
private theorem part17 : run tm (pair 14 14 2) 66=some (pair 14 13 3) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part18 : run tm (pair 14 13 3) 116=some (pair 14 12 4) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part19 : run tm (pair 14 12 4) 58=some (pair 14 11 5) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part20 : run tm (pair 14 11 5) 86=some (pair 14 10 6) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part21 : run tm (pair 14 10 6) 50=some (pair 14 9 7) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part22 : run tm (pair 14 9 7) 60=some (pair 14 8 8) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part23 : run tm (pair 14 8 8) 42=some (pair 14 7 9) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part24 : run tm (pair 14 7 9) 92=some (pair 14 6 10) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part25 : run tm (pair 14 6 10) 34=some (pair 14 5 11) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part26 : run tm (pair 14 5 11) 96=some (pair 14 4 12) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part27 : run tm (pair 14 4 12) 26=some (pair 14 3 13) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part28 : run tm (pair 14 3 13) 108=some (pair 14 2 14) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl
private theorem part29 : run tm (pair 14 2 14) 50=some (pair 14 1 15) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl

theorem at1904 : run tm (blank 5) 1904=some (output 17 16) := by
  have s0 := boot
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
  exact link s30 (unitAll 15)

theorem exactly1904 (t : ℕ) :
    run tm (blank 5) t=some (output 17 16) ↔ t=1904 := by
  constructor
  · intro e
    obtain ⟨a,g,_⟩ := Cross49.after (halts 16) at1904 e
    obtain ⟨b,h,_⟩ := Cross49.after (halts 16) e at1904
    omega
  rintro rfl
  exact at1904

end Goldbach18.Port56.Restore59
#print axioms Goldbach18.Port56.Restore59.at1904
#print axioms Goldbach18.Port56.Restore59.exactly1904
