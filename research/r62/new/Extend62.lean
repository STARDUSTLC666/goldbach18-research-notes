import Check62
/-! On the last two mid-table completions, C(2,5) reaches a common
expanding family of configurations. Every return adds two cells to
a solid block, with no restriction on the suffix after that block. -/
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 22000
namespace Goldbach18.Extend62
open Cross49 Patch60 Masks61 Change62

abbrev table (r : Option Digit) := machine (partialWord (fill .mid (some 22,some 23,r)))
def raw (r : Option (Move 18)) : Machine 18
  | 0 => (none,some (true,true,1))
  | 1 => (some (false,false,5),some (true,true,6))
  | 2 => (some (false,false,15),some (true,false,2))
  | 3 => (some (false,false,5),some (false,true,16))
  | 4 => (some (true,false,7),some (false,false,9))
  | 5 => (some (true,false,16),some (false,false,17))
  | 6 => (some (false,true,14),some (false,true,7))
  | 7 => (some (false,false,10),some (true,true,8))
  | 8 => (some (false,false,9),some (true,true,7))
  | 9 => (some (true,false,15),some (true,false,9))
  | 10 => (some (true,true,15),some (true,false,11))
  | 11 => (some (true,false,5),some (true,false,12))
  | 12 => (some (false,true,5),some (true,false,10))
  | 13 => (some (false,true,14),some (true,true,13))
  | 14 => (some (false,true,3),some (true,true,0))
  | 15 => (some (false,true,14),some (true,false,2))
  | 16 => (some (true,false,4),some (true,true,16))
  | _ => (r,some (false,true,9))

abbrev core := raw none
lemma identical : core = table none := by
  apply funext
  decide +kernel


def frame (n : ℕ) (r : Bits) :=
  R (14 : Fin 18) [false] (false::true::false::one (2*n+5) (false::r))
def margin : Bits := [false,true,true,true,false,true]
def suffix : Bits := [true,true,true,true,true,false,true,false,true,false]

lemma outward (n : ℕ) (l r : Bits) :
    Go core (2*n+3) (R 7 l (one (2*n+3) r)) (R 8 (one (2*n+3) l) r) := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)+3=2*n+3+2 by omega]
    have x : Go core 2 (R 7 l (one (2*n+3+2) r))
        (R 7 (true::true::l) (one (2*n+3) r)) := rfl
    have g := x.plus (ih (true::true::l))
    unfold one at g
    rw [rep_push,rep_push] at g
    exact g.time (by omega)

theorem expand (n : ℕ) (r : Bits) :
    Go core (4*n+26) (frame n r) (frame (n+1) r) := by
  have a : Go core 11 (frame n r) (R 7 margin (one (2*n+3) (false::r))) := rfl
  have b := outward n margin (false::r)
  have c := Go.stepL (show act core 8 false=some (false,false,9) from rfl)
    (one (2*n+3) margin) r
  have d := Go.sweepL (show act core 9 true=some (true,false,9) from rfl)
    (2*n+3) margin (false::r)
  have e : Go core 8 (L 9 margin (one (2*n+3) (false::r))) (frame (n+1) r) := by
    unfold frame
    rw [show 2*(n+1)+5=2*n+3+4 by omega]
    rfl
  exact ((((a.plus b).plus c).plus d).plus e).time (by omega)

lemma start32 : Go (table (some 32)) 70 (pairTape 14 2 5 (zero 8 []) []) (frame 0 suffix) := by
  have e : table (some 32) = raw (some (true,true,7)) := by
    apply funext
    decide +kernel
  rw [e]; rfl
lemma start46 : Go (table (some 46)) 64 (pairTape 14 2 5 (zero 8 []) []) (frame 0 suffix) := by
  have e : table (some 46) = raw (some (true,false,11)) := by
    apply funext
    decide +kernel
  rw [e]; rfl

/-- The exact return time is t + 2n² + 24n, with the first t depending on R0. -/
theorem orbit {M : Machine 18} (e : Extends core M id) {t : ℕ}
    (s : run M (pair 14 2 5) t=some (view (frame 0 suffix))) (n : ℕ) :
    run M (pair 14 2 5) (t+2*n*n+24*n)=some (view (frame n suffix)) := by
  induction n with
  | zero => exact s
  | succ n ih =>
    rw [show t+2*(n+1)*(n+1)+24*(n+1)=t+2*n*n+24*n+(4*n+26) by ring,run_add,ih]
    exact e.run (iterate_sound (expand n suffix))

theorem reject {w : Word} {z : Fin 18} (h : w ∈ space (plan .mid false true))
    (a : w 22=22) (b : w 24=23) (r : w 34=32 ∨ w 34=46) :
    ¬Valid (machine w) 14 z := by
  have x : Extends (table (some (w 34))) (machine w) id :=
    covered (extend h (x:=(some 22,some 23,some (w 34)))
      (.inr (congrArg some a.symm)) (.inr (congrArg some b.symm)) (.inr rfl))
  have y : Extends core (machine w) id := by
    rw [identical]
    exact covered (extend h (x:=(some 22,some 23,none))
        (.inr (congrArg some a.symm)) (.inr (congrArg some b.symm)) (.inl rfl))
  obtain ⟨t,k⟩ : ∃ t, Go (table (some (w 34))) t
      (pairTape 14 2 5 (zero 8 []) []) (frame 0 suffix) := by
    rcases r with v|v
    · rw [v];exact ⟨70,start32⟩
    · rw [v];exact ⟨64,start46⟩
  have p := iterate_sound k
  rw [view_pairTape (allZero_zero 8 allZero_nil) allZero_nil] at p
  have base : run (machine w) (pair 14 2 5) t=some (view (frame 0 suffix)) := x.run p
  intro v
  obtain ⟨j,d,_,g⟩ := upper v (p:=2) (q:=5) (by decide) (by decide) (.inr rfl)
  obtain ⟨i,l,_⟩ := after (v.stops d) g (orbit y base (j+1))
  omega

end Goldbach18.Extend62
#print axioms Goldbach18.Extend62.expand
#print axioms Goldbach18.Extend62.start32
#print axioms Goldbach18.Extend62.start46
#print axioms Goldbach18.Extend62.orbit
#print axioms Goldbach18.Extend62.reject
