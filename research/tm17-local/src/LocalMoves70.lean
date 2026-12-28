import LocalWrite70
/-! # Integer-tape rules and a definitive counterexample
The wrong update at (25,2) cannot be repaired by waiting. The machine
halts there in less time than it takes its required successor to halt.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace TM17.Local
open Wheel (passes primePass window)
variable {p q : ℕ}

theorem leftDrop (hp : 2≤p) (q : ℕ) (bad : ¬passes p) :
    run table (C p q) (2*p+6)=some (C (p-1) (q+1)) := by
  have h := iterate_sound (leftMiss hp q bad [] [])
  rwa [view_pairTape allZero_nil allZero_nil,view_pairTape allZero_nil allZero_nil] at h

theorem rightDrop (hp : 2≤p) (hq : 2≤q) (a : passes p) (b : ¬passes q) :
    run table (C p q) (2*(p+q)+14)=some (C (p-1) (q+1)) := by
  have h := iterate_sound (rightMiss hp hq a b [] [])
  rwa [view_pairTape allZero_nil (allZero_cons allZero_nil),
    view_pairTape allZero_nil (allZero_cons allZero_nil)] at h

theorem promote (hp : 2≤p) (hq : 2≤q) (a : passes p) (b : passes q) :
    run table (C p q) (2*(p+q)+15)=some (C (p+q) 2) := by
  have h := iterate_sound (bothPass hp hq a b [] [])
  rwa [view_pairTape allZero_nil (allZero_cons (allZero_cons (allZero_cons allZero_nil))),
    view_pairTape (allZero_cons allZero_nil) allZero_nil] at h

theorem allPrimes (hp : p.Prime) (hq : q.Prime) :
    run table (C p q) (2*(p+q)+15)=some (C (p+q) 2) :=
  promote hp.two_le hq.two_le (primePass hp) (primePass hq)

def Window (n : ℕ) : Prop :=
  ∀ p q, 2≤p → 2≤q → p≤n → q≤n →
    (Nat.Prime p ∧ Nat.Prime q → reaches table (C p q) (C (p+q) 2)) ∧
    (¬(Nat.Prime p ∧ Nat.Prime q) → reaches table (C p q) (C (p-1) (q+1)))

theorem through24 : Window 24 := by
  intro p q hp hq ep eq
  constructor
  · rintro ⟨a,b⟩
    exact ⟨_,by omega,allPrimes a b⟩
  · intro bad
    rw [← window hp ep, ← window hq eq] at bad
    by_cases first : passes p
    · exact ⟨_,by omega,rightDrop hp hq first (fun second => bad ⟨first,second⟩)⟩
    exact ⟨_,by omega,leftDrop hp q first⟩

theorem positive : (3 : Fin 17)≠2 ∧ run table (blank 0) 23=some (C 2 2) ∧
    (∀ q,run table (C 1 q) 2=some (H (q+1))) ∧
    (∀ n,step table (H n)=none) ∧
    (∀ p q, Nat.Prime p → Nat.Prime q → reaches table (C p q) (C (p+q) 2)) ∧
    Window 24 :=
  ⟨by decide,boot,unit,halt,fun _ _ a b => ⟨_,by omega,allPrimes a b⟩,through24⟩

private theorem append {i j : ℕ} {x y z : Config 17}
    (a : run table x i=some y) (b : run table y j=some z) :
    run table x (i+j)=some z := by
  rw [run_add,a]
  exact b

/-- Cost of i decrements at fixed total s ending at left argument a. -/
def ticks (s a : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => (if passes (a+i+1) then 2*s+14 else 2*(a+i+1)+6)+ticks s a i

theorem descend (s a i : ℕ) (ha : 1≤a) (bound : a+i+2≤s)
    (noHit : ∀ j, a<j → j≤a+i → ¬(passes j ∧ passes (s-j))) :
    run table (C (a+i) (s-(a+i))) (ticks s a i)=some (C a (s-a)) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hp : 2≤a+i+1 := by omega
    have hq : 2≤s-(a+i+1) := by omega
    have stepDown : run table (C (a+i+1) (s-(a+i+1)))
        (if passes (a+i+1) then 2*s+14 else 2*(a+i+1)+6) =
        some (C (a+i) (s-(a+i))) := by
      rw [show s-(a+i)=s-(a+i+1)+1 by omega]
      by_cases g : passes (a+i+1)
      · have miss := noHit (a+i+1) (by omega) le_rfl
        have t := rightDrop hp hq g (fun h => miss ⟨g,h⟩)
        rw [show a+i+1+(s-(a+i+1))=s by omega] at t
        rw [ite_eq_left g]
        exact t
      · rw [ite_eq_right g]
        exact leftDrop hp _ g
    exact append stepDown (ih (by omega) (fun j lo hi => noHit j lo (by omega)))

theorem stop27 : run table (C 27 2) 1322=some (H 29) := by
  have d := descend 29 1 26 (by decide) (by decide)
    (by intro j lo hi; unfold passes; omega)
  have path := append d (unit 28)
  rw [show 1+26=27 by decide,show 29-27=2 by decide,
    show ticks 29 1 26+2=1322 by decide +kernel,show 28+1=29 by decide] at path
  exact path

theorem wrongStop : run table (C 25 2) 1391=some (H 29) ∧ step table (H 29)=none := by
  have path := append (promote (by decide : 2≤25) (by decide : 2≤2) (by decide) (by decide))
    stop27
  rw [show 2*(25+2)+15+1322=1391 by decide] at path
  exact ⟨path,halt 29⟩

theorem targetStop : run table (C 24 3) 2417=some (H 29) := by
  have d := descend 27 2 22 (by decide) (by decide)
    (by intro j lo hi; unfold passes; omega)
  have hit := promote (by decide : 2≤2) (by decide : 2≤25) (by decide) (by decide)
  have path := append (append d hit) stop27
  rw [show 2+22=24 by decide,show 27-24=3 by decide,
    show ticks 27 2 22+(2*(2+25)+15)+1322=2417 by decide +kernel] at path
  exact path

private theorem noLater {x y z : Config 17} {i j : ℕ} (less : i<j)
    (a : run table x i=some y) (b : step table y=none) (c : run table x j=some z) : False := by
  rw [show j=i+(1+(j-i-1)) by omega,run_add,a] at c
  change run table y (1+(j-i-1))=some z at c
  rw [run_add] at c
  change (step table y).bind _=some z at c
  rw [b] at c
  contradiction

theorem firstMiss : ¬reaches table (C 25 2) (C 24 3) := by
  rintro ⟨t,_,visit⟩
  exact noLater (by omega : 1391<t+2417) wrongStop.1 wrongStop.2 (append visit targetStop)

theorem maxWindow (n : ℕ) : Window n ↔ n≤24 := by
  constructor
  · intro all
    by_contra! lt
    exact firstMiss ((all 25 2 (by decide) (by decide) lt (by omega)).2 (by decide))
  · intro le p q hp hq ep eq
    exact through24 p q hp hq (ep.trans le) (eq.trans le)

theorem notSpec : ¬Spec table 0 3 2 :=
  fun h => firstMiss ((h.rules 25 2 (by decide) (by decide)).2 (by decide))

end TM17.Local
#print axioms TM17.Local.leftDrop
#print axioms TM17.Local.rightDrop
#print axioms TM17.Local.promote
#print axioms TM17.Local.allPrimes
#print axioms TM17.Local.positive
#print axioms TM17.Local.descend
#print axioms TM17.Local.wrongStop
#print axioms TM17.Local.targetStop
#print axioms TM17.Local.firstMiss
#print axioms TM17.Local.maxWindow
#print axioms TM17.Local.notSpec
