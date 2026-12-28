import Unbounded68
/-! When both wheel tests pass there is no later opportunity to perform
the ordinary shift. This distinguishes wrong updates from mere delays. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace TM17.Wheel

variable {M : Machine 17} {x y z : Config 17} {i j p q t s : ℕ} {v : Bool}

lemma suffix (a : run M x i=some y) (b : run M x j=some z) (le : i≤j) :
    run M y (j-i)=some z := by
  rw [←Nat.add_sub_of_le le,run_add,a] at b
  exact b

lemma outputIndex (h : H i=H j) : i=j := by
  have bound {a b : ℕ} (e : H a=H b) : a≤b := by
    by_contra! lt
    have yes : (H a).2 a=true := by apply decide_eq_true;omega
    have no : (H b).2 a=false := by apply decide_eq_false;omega
    rw [e,no] at yes
    contradiction
  exact le_antisymm (bound h) (bound h.symm)

theorem outputLower (hp : 1≤p) (hq : 2≤q) (h : run (table v) (C p q) t=some (H s)) :
    p+q≤s := by
  induction t using Nat.strong_induction_on generalizing p q with
  | ind t ih =>
    rcases alternative v hp hq with ⟨m,_,stop⟩|⟨m,hm,promoted⟩
    · have e := le_antisymm (later (halt v s) h stop) (later (halt v (p+q)) stop h)
      rw [e,h] at stop
      exact (outputIndex (Option.some.inj stop)).symm.le
    · have le := later (halt v s) h promoted
      have g := suffix promoted h le
      have up := ih (t-m) (by omega) (by omega) (by decide) g
      omega

theorem decline (v : Bool) (hp : 2≤p) (hq : 2≤q) :
    reaches (table v) (C p q) (C (p-1) (q+1)) ↔ ¬(passes p ∧ passes q) := by
  refine ⟨?_,drop v hp hq⟩
  rintro ⟨t,ht,h⟩ ⟨a,b⟩
  have jump := promote v hp hq a b
  have alt := alternative v (by omega : 1≤p-1) (by omega : 2≤q+1)
  rw [show p-1+(q+1)=p+q by omega] at alt
  rcases alt with ⟨m,_,stop⟩|⟨m,hm,hit⟩
  · have g := append h stop
    have le := later (halt v (p+q)) g jump
    have impossible := outputLower (by omega) (by decide) (suffix jump g le)
    omega
  · have g := append h hit
    have loop := suffix jump g (by omega)
    exact aperiodic v (by omega : 1≤p+q) (by decide : 2≤2) ⟨_,by omega,loop⟩

theorem firstMiss (v : Bool) : ¬reaches (table v) (C 25 2) (C 24 3) := by
  have iffCase := decline v (by decide : 2≤25) (by decide : 2≤2)
  exact fun h => (iffCase.mp h) (by decide)

theorem maxWindow (v : Bool) (n : ℕ) : Window (table v) n ↔ n≤24 := by
  constructor
  · intro all
    by_contra! lt
    exact firstMiss v ((all 25 2 (by decide) (by decide) lt (by omega)).2 (by decide))
  · intro le p q hp hq ep eq
    exact through24 v p q hp hq (ep.trans le) (eq.trans le)

theorem bad (v : Bool) : ¬pairRules (table v) 8 :=
  fun all => firstMiss v ((all 25 2 (by decide) (by decide)).2 (by decide))

theorem notSpec (v : Bool) : ¬Spec (table v) 0 8 2 := fun h => bad v h.rules

/-- For total 29 no pair passes both tests. Count all 26 decrements,
including the two extra steps needed when only the second test fails. -/
def time29 : ℕ → ℕ
  | 0 => 2
  | i+1 => (if passes (i+2) then 67 else 65)+time29 i

theorem descend29 (v : Bool) (i : ℕ) (hi : i≤26) :
    run (table v) (C (i+1) (28-i)) (time29 i)=some (H 29) := by
  induction i with
  | zero => exact unit v 28
  | succ i ih =>
    have sum : i+2+(28-(i+1))=29 := by omega
    have low : 2≤28-(i+1) := by omega
    have path : run (table v) (C (i+2) (28-(i+1))) (if passes (i+2) then 67 else 65)
        =some (C (i+1) (28-i)) := by
      rw [show 28-i=28-(i+1)+1 by omega]
      by_cases a : passes (i+2)
      · have b : ¬passes (28-(i+1)) := by unfold passes at *;omega
        have r := rightDrop v (by omega : 2≤i+2) low a b
        rw [sum] at r
        rw [ite_eq_left a]
        exact r
      · have r := leftDrop v (by omega : 2≤i+2) (28-(i+1)) a
        rw [sum] at r
        rw [ite_eq_right a]
        exact r
    exact append path (ih (by omega))

lemma ticks : 2*(25+2)+13+time29 26=1779 := by decide +kernel

theorem wrongStop (v : Bool) :
    run (table v) (C 25 2) 1779=some (H 29) ∧ step (table v) (H 29)=none := by
  rw [←ticks]
  exact ⟨append (promote v (by decide : 2≤25) (by decide : 2≤2) (by decide) (by decide))
    (descend29 v 26 (by decide)),halt v 29⟩

end TM17.Wheel
#print axioms TM17.Wheel.decline
#print axioms TM17.Wheel.maxWindow
#print axioms TM17.Wheel.notSpec
#print axioms TM17.Wheel.wrongStop
