import Schedule68
import Mathlib.Data.Nat.Prime.Infinite
/-! # Actual mergers in the blank run of the two 17-state mod-six tables

A stage is the interval [clock n, clock (n+1)). The witness in `BadStage`
is a configuration of the real run over the integer tape. We do not
assume that some specially chosen pair is the only one appearing in
that interval. Uniqueness of the merger follows from nonrepetition.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace TM17.Wheel

/-- A pair seen on the blank run which promotes and can never make
the ordinary shift, even after waiting arbitrarily long. -/
structure StageMerge (v : Bool) (n p q t : ℕ) : Prop where
  lower : clock n ≤ t
  upper : t < clock (n+1)
  left : 2 ≤ p
  right : 2 ≤ q
  total : p+q = 2*n+4
  seen : run (table v) (blank 0) t = some (C p q)
  merged : reaches (table v) (C p q) (C (p+q) 2)
  forbidden : ¬reaches (table v) (C p q) (C (p-1) (q+1))

/-- A genuine wrong arithmetic update in stage n of the blank run. -/
def BadStage (v : Bool) (n : ℕ) : Prop :=
  ∃ p q t : ℕ, StageMerge v n p q t ∧ ¬(p.Prime ∧ q.Prime)

variable {v : Bool} {n p q t a b u : ℕ}

theorem StageMerge.exactTime (h : StageMerge v n p q t) :
    clock (n+1)-t = 2*(p+q)+13 ∧
    run (table v) (C p q) (clock (n+1)-t) = some (C (p+q) 2) := by
  have both : passes p ∧ passes q := by
    by_contra bad
    exact h.forbidden (drop v h.left h.right bad)
  have next := scheduled v (n+1)
  rw [show 2*(n+1)+2=p+q by have := h.total; omega] at next
  have move := promote v h.left h.right both.1 both.2
  have path := append h.seen move
  have same := path.trans next.symm
  have eq : t + (2*(p+q)+13) = clock (n+1) := by
    rcases lt_trichotomy (t+(2*(p+q)+13)) (clock (n+1)) with lt|eq|gt
    · exact (nonrepeating v _ _ lt same).elim
    · exact eq
    · exact (nonrepeating v _ _ gt same.symm).elim
  exact ⟨by omega, suffix h.seen next h.upper.le⟩

/-- The separator is the very first zero to the right of the head. -/
private theorem leftIndex (h : C p q = C a b) : p=a := by
  have le {i j k l : ℕ} (e : C i j = C k l) : i≤k := by
    by_contra! lt
    have one : (C i j).2 ((k:ℤ)+1)=true := by apply decide_eq_true; omega
    have zero : (C k l).2 ((k:ℤ)+1)=false := by apply decide_eq_false; omega
    rw [e,zero] at one
    contradiction
  exact le_antisymm (le h) (le h.symm)

/-- Uniqueness concerns the actual configuration at an actual time,
including configurations outside any preselected sequence of visits. -/
theorem StageMerge.unique (h : StageMerge v n p q t) (g : StageMerge v n a b u) :
    p=a ∧ q=b ∧ t=u := by
  have xt := h.exactTime.1
  have xu := g.exactTime.1
  have ht := h.upper
  have hu := g.upper
  have st := h.total
  have su := g.total
  have same : t=u := by omega
  have path := h.seen
  rw [same,g.seen] at path
  have eq := leftIndex (Option.some.inj path)
  exact ⟨eq.symm,by omega,same⟩

private theorem makeMerge (v : Bool) (lo : clock n ≤ t) (hp : 2≤p) (hq : 2≤q)
    (sum : p+q = 2*n+4) (seen : run (table v) (blank 0) t = some (C p q))
    (good : passes p ∧ passes q) (time : t+(2*(p+q)+13)=clock (n+1)) :
    StageMerge v n p q t :=
  ⟨lo,by omega,hp,hq,sum,seen,⟨_,by omega,promote v hp hq good.1 good.2⟩,
    fun shift => (decline v hp hq).mp shift good⟩

def stageRight (n : ℕ) : ℕ :=
  if n=0 then 2 else if passes (2*n+1) then 3 else 5

def stageLeft (n : ℕ) : ℕ := 2*n+4-stageRight n

def mergeClock (n : ℕ) : ℕ := clock (n+1)-(2*(2*n+4)+13)

theorem stageRightPrime (n : ℕ) : (stageRight n).Prime ∧ stageRight n ≤ 5 := by
  unfold stageRight
  split
  · decide
  split <;> decide

theorem stageMerge (v : Bool) (n : ℕ) :
    StageMerge v n (stageLeft n) (stageRight n) (mergeClock n) := by
  suffices h : ∃ t, StageMerge v n (stageLeft n) (stageRight n) t by
    obtain ⟨t,g⟩ := h
    have span := g.exactTime.1
    have hi := g.upper
    have s := g.total
    rw [show mergeClock n=t by unfold mergeClock; omega]
    exact g
  unfold stageLeft stageRight
  by_cases small : n=0
  · subst n
    rw [ite_eq_left rfl]
    exact ⟨_,makeMerge v (n:=0) le_rfl (by decide) (by decide)
      (by decide) (scheduled v 0) (by decide) (by decide +kernel)⟩
  rw [ite_eq_right small]
  have first := leftDrop v (by omega : 2≤2*n+2) 2 (by unfold passes; omega)
  rw [show 2*n+2+2=2*n+4 by omega,show 2*n+2-1=2*n+1 by omega] at first
  have path := append (scheduled v n) first
  have last : clock (n+1) = clock n +
      (if passes (2*n+1) then 4*(2*n+4)+20 else 8*(2*n+4)+34) := by
    rw [clock,duration,ite_eq_right (by omega : ¬2*n+2=2),
      show 2*n+2-1=2*n+1 by omega]
  by_cases next : passes (2*n+1)
  · rw [ite_eq_left next] at last ⊢
    rw [show 2*n+4-3=2*n+1 by omega]
    exact ⟨_,makeMerge v (by omega) (by omega) (by decide) (by omega)
      path ⟨next,by decide⟩ (by omega)⟩
  · rw [ite_eq_right next] at last ⊢
    have facts : 4≤n ∧ n%3=1 := by unfold passes at next; omega
    have second := leftDrop v (by omega : 2≤2*n+1) 3 next
    have third := leftDrop v (by omega : 2≤2*n) 4 (by unfold passes; omega)
    rw [show 2*n+1-1=2*n by omega] at second
    rw [show 2*n+4-5=2*n-1 by omega]
    exact ⟨_,makeMerge v (by omega) (by omega) (by decide) (by omega)
      (append (append path second) third) ⟨by unfold passes; omega,by decide⟩ (by omega)⟩

/-- The left entry alone decides correctness. The right entry is
always one of the three primes 2, 3, 5. -/
theorem badStageIff (v : Bool) (n : ℕ) : BadStage v n ↔ ¬(stageLeft n).Prime := by
  constructor
  · rintro ⟨p,q,t,h,bad⟩ prime
    obtain ⟨rfl,rfl,_⟩ := (stageMerge v n).unique h
    exact bad ⟨prime,(stageRightPrime n).1⟩
  · intro bad
    exact ⟨_,_,_,stageMerge v n,fun e => bad e.1⟩

theorem stageAlternative (v : Bool) (n : ℕ) :
    BadStage v n ∨ ∃ p q : ℕ, p+q=2*n+4 ∧ p.Prime ∧ q.Prime ∧ min p q≤5 := by
  by_cases good : (stageLeft n).Prime
  · obtain ⟨pr,le⟩ := stageRightPrime n
    exact .inr ⟨_,_,(stageMerge v n).total,good,pr,(min_le_right _ _).trans le⟩
  exact .inl ((badStageIff v n).mpr good)

/-- The disjunction is inclusive. The wheel rejects the correct update
at (25,3) even though the same sum 28 admits (23,5). -/
theorem coexist (v : Bool) :
    BadStage v 12 ∧ ∃ p q : ℕ, p+q=28 ∧ p.Prime ∧ q.Prime ∧ min p q≤5 :=
  ⟨(badStageIff v 12).mpr (by decide +kernel),⟨23,5,by decide⟩⟩

/-- Every odd prime is actually selected with partner 3, in the
stage with total p+3. The whole stage contains no bad merger. -/
theorem genuinePrime (v : Bool) (p : ℕ) (hp : p.Prime) (lo : 3≤p) :
    StageMerge v ((p-1)/2) p 3 (mergeClock ((p-1)/2)) ∧ ¬BadStage v ((p-1)/2) := by
  have pass := primePass hp
  have odd : p%2=1 := by unfold passes at pass; omega
  have right : stageRight ((p-1)/2)=3 := by
    rw [stageRight,ite_eq_right (by omega : ¬(p-1)/2=0),
      show 2*((p-1)/2)+1=p by omega,ite_eq_left pass]
  have left : stageLeft ((p-1)/2)=p := by unfold stageLeft; rw [right]; omega
  have hit := stageMerge v ((p-1)/2)
  rw [left,right] at hit
  refine ⟨hit,?_⟩
  rw [badStageIff,left]
  exact fun bad => bad hp

/-- Primes congruent to 1 modulo 6 are also selected with partner 5
in the immediately following stage. -/
theorem genuineAgain (v : Bool) (p : ℕ) (hp : p.Prime) (res : p%6=1) :
    StageMerge v ((p-1)/2+1) p 5 (mergeClock ((p-1)/2+1)) ∧
    ¬BadStage v ((p-1)/2+1) := by
  have low := hp.two_le
  have reject : ¬passes (2*((p-1)/2+1)+1) := by unfold passes; omega
  have right : stageRight ((p-1)/2+1)=5 := by
    rw [stageRight,ite_eq_right (by omega : ¬(p-1)/2+1=0),ite_eq_right reject]
  have left : stageLeft ((p-1)/2+1)=p := by unfold stageLeft; rw [right]; omega
  have hit := stageMerge v ((p-1)/2+1)
  rw [left,right] at hit
  refine ⟨hit,?_⟩
  rw [badStageIff,left]
  exact fun bad => bad hp

theorem unboundedCorrect (v : Bool) (N : ℕ) : ∃ n>N, ¬BadStage v n := by
  obtain ⟨p,lo,hp⟩ := Nat.exists_infinite_primes (2*N+3)
  exact ⟨(p-1)/2,by omega,(genuinePrime v p hp (by omega)).2⟩

end TM17.Wheel

#print axioms TM17.Wheel.StageMerge.exactTime
#print axioms TM17.Wheel.StageMerge.unique
#print axioms TM17.Wheel.stageMerge
#print axioms TM17.Wheel.badStageIff
#print axioms TM17.Wheel.stageAlternative
#print axioms TM17.Wheel.coexist
#print axioms TM17.Wheel.genuinePrime
#print axioms TM17.Wheel.genuineAgain
#print axioms TM17.Wheel.unboundedCorrect
