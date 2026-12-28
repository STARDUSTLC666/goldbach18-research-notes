import FoldResult68
/-! Exact times of an infinite family of erroneous updates actually
encountered from the all-zero start, for the 14-state quotient. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000
namespace Goldbach18.Fold68
open Port56
variable {p q : ℕ}

lemma failFirst (a : ℕ) (l r : Bits) (h : ¬accept false (a+2)) :
    Go (engine false) (a+1+(a+3)+1) (start a l r) (bad a l r) := by
  have x := Go.stepL ((edge false a).2 h) (one (a+3) (false::l)) r
  have y := Go.sweepL (show act (engine false) 2 true=some (true,false,2) from rfl)
    (a+3) (false::l) (false::r)
  have z := Go.stepL (show act (engine false) 2 false=some (false,false,15) from rfl)
    l (one (a+3) (false::r))
  exact (((travels false a l r).plus x).plus y).plus z

lemma drop (hp : 2≤p) (hq : 2≤q) (u : ¬pass p) :
    run (engine false) (pair 14 p q) (4*p+10)=some (pair 14 (p-1) (q+1)) := by
  obtain ⟨a,rfl⟩ : ∃ a, p=a+2 := ⟨p-2,by omega⟩
  obtain ⟨b,rfl⟩ : ∃ b, q=b+2 := ⟨q-2,by omega⟩
  have x := beginTest (filterRows false) a [false] (one (b+3) [false])
  have y := failFirst a [false] (one (b+3) [false]) (mt (pass_iff hp).mp u)
  have z := Go.stepR (show act (engine false) 15 false=some (false,true,14) from rfl)
    [] (false::one (a+3) (false::one (b+3) [false]))
  have t := ((x.plus y).plus z).plus (ordinary (filterRows false) (a+1) (b+2) [] [])
  have r : Go (engine false) (4*(a+2)+10)
      (pairTape 14 (a+2) (b+2) [false] [])
      (pairTape 14 (a+1) (b+2+1) [false] []) := t.time (by omega)
  have s := iterate_sound r
  rw [view_pairTape (allZero_cons allZero_nil) allZero_nil,
      view_pairTape (allZero_cons allZero_nil) allZero_nil] at s
  exact s

lemma even (i : ℕ) :
    run (engine false) (blank 5) (8*i*i+62*i+68)=some (pair 14 (4+2*i) 2) := by
  induction i with
  | zero =>
    have a := sync (p:=2) (q:=2) le_rfl le_rfl (accepts_two false) (accepts_two false)
    rw [show 8*0*0+62*0+68=32+36 by decide,run_add,boots]
    exact a
  | succ i ih =>
    have d := drop (p:=4+2*i) (q:=2) (by omega) le_rfl (by unfold pass; omega)
    have f := sync (p:=4+2*i-1) (q:=3) (by omega) (by decide)
      ((pass_iff (by omega)).mpr (by unfold pass;omega))
      ((pass_iff (by decide)).mpr (by unfold pass;decide))
    rw [show 8*(i+1)*(i+1)+62*(i+1)+68=
      (8*i*i+62*i+68)+(4*(4+2*i)+10)+(4*(4+2*i-1+3)+20) by
        rw [show 4+2*i-1=3+2*i by omega];ring,run_add,run_add,ih]
    change (run (engine false) (pair 14 (4+2*i) 2) (4*(4+2*i)+10)).bind _=_
    rw [d,show 4+2*(i+1)=4+2*i-1+3 by omega]
    exact f

variable (k : ℕ) [NeZero k] (h : k=14 ∨ k=17)
include h

theorem odd (i : ℕ) :
    run (tm k) (blank 0) (8*i*i+70*i+94)=some (pair 10 (3+2*i) 3) := by
  obtain ⟨_,_,s,o,_⟩ := matchesTable k h
  rw [←s,←o]
  apply transport k h (x:=blank 5) (y:=pair 14 (3+2*i) 3)
  rw [show 8*i*i+70*i+94=8*i*i+62*i+68+(4*(4+2*i)+10) by ring,run_add,even]
  rw [show 3+2*i=4+2*i-1 by omega]
  exact drop (p:=4+2*i) (q:=2) (by omega) le_rfl (by unfold pass;omega)

theorem badVisits (i : ℕ) :
    run (tm k) (blank 0) (72*i*i+354*i+376)=some (pair 10 (9+6*i) 3) ∧
    ¬Correct k (9+6*i) 3 ∧
    ¬reaches (tm k) (pair 10 (9+6*i) 3) (pair 10 (8+6*i) 4) := by
  have x : pass (9+6*i) := by unfold pass;omega
  have y : pass 3 := by unfold pass;decide
  refine ⟨?_,(failures k h (by omega) (by decide)).mpr ⟨x,y,?_⟩,?_⟩
  · have t := odd k h (3*i+3)
    rw [show 3+2*(3*i+3)=9+6*i by ring,
      show 8*(3*i+3)*(3*i+3)+70*(3*i+3)+94=72*i*i+354*i+376 by ring] at t
    exact t
  · intro a
    have d := (Nat.dvd_prime a.1).mp (show 3 ∣ 9+6*i from ⟨3+2*i,by ring⟩)
    omega
  rw [show 8+6*i=9+6*i-1 by omega]
  exact fun r => (exactDrop k h (p:=9+6*i) (q:=3) (by omega) (by decide)).mp r ⟨x,y⟩

theorem partialSolution :
    (10 : Fin k) ≠ 13 ∧ reaches (tm k) (blank 0) (pair 10 2 2) ∧
    (∀ q, reaches (tm k) (pair 10 1 q) (output 13 (q+1))) ∧
    (∀ n, step (tm k) (output 13 n)=none) ∧
    (∀ p q : ℕ, p.Prime → q.Prime → reaches (tm k) (pair 10 p q) (pair 10 (p+q) 2)) ∧
    (∀ n, Window k n ↔ n≤8) :=
  ⟨(matchesTable k h).2.2.2.2.2.1,⟨32,by decide,launch k h⟩,
    fun q => ⟨6,by decide,boundary k h q⟩,halt k h,
    fun _ _ a b => ⟨_,by omega,primes k h a b⟩,sharp k h⟩

end Goldbach18.Fold68
#print axioms Goldbach18.Fold68.drop
#print axioms Goldbach18.Fold68.even
#print axioms Goldbach18.Fold68.odd
#print axioms Goldbach18.Fold68.badVisits
#print axioms Goldbach18.Fold68.partialSolution
