import Reach17
/-! The left-prime/right-composite branch on the genuine first-solution
frontier. These constraints are properties of a search order, not official
restrictions on all machines. -/
set_option autoImplicit false
namespace TM17.Reach
open Rows (Has EarlierClear Halt BlankSpec)
variable {k : ℕ} {M : Machine k} {s : Fin k}
  {C : ℕ → ℕ → Config k → Prop} {x y : Config k} {p q t n : ℕ}

def tiny (s : ℕ) : Bool :=
  [2,3,5,7].any fun j => decide (j≤s ∧ Nat.Prime j ∧ Nat.Prime (s-j))

private theorem smallTable : ∀ i : Fin 47, tiny (4+2*i.val)=true := by decide +kernel

theorem small {s : ℕ} (lo : 4≤s) (hi : s<98) (ev : s%2=0) :
    ∃ i j : ℕ, i.Prime ∧ j.Prime ∧ i+j=s ∧ j≤7 := by
  have h := smallTable ⟨(s-4)/2,by omega⟩
  change tiny (4+2*((s-4)/2))=true at h
  rw [show 4+2*((s-4)/2)=s by omega] at h
  obtain ⟨j,mem,e⟩ := List.any_eq_true.mp h
  obtain ⟨le,pj,pi⟩ := of_decide_eq_true e
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  exact ⟨_,_,pi,pj,by omega,by omega⟩

/-- Exact lower boundary, including its smallest example. -/
theorem rightRange (hp : p.Prime) (hq : 2≤q) (lt : q<p) (bad : ¬q.Prime)
    (ev : (p+q)%2=0) (clear : EarlierClear (p+q) q) :
    98≤p+q ∧ 9≤q ∧ 11≤p ∧ q%2=1 := by
  have odd : q%2=1 := by
    by_contra! h
    have e := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
      (Nat.dvd_of_mod_eq_zero (by omega))
    omega
  have lower : 9≤q := by
    by_contra! h
    have : q=3 ∨ q=5 ∨ q=7 := by omega
    rcases this with rfl|rfl|rfl <;> exact bad (by decide)
  refine ⟨?_,lower,by omega,odd⟩
  by_contra! upper
  obtain ⟨a,b,pa,pb,eq,le⟩ := small (by omega) upper ev
  have := clear a b pa pb eq
  omega

theorem example98 : Nat.Prime 89 ∧ ¬Nat.Prime 9 ∧ EarlierClear 98 9 := by
  refine ⟨by decide,by decide,?_⟩
  have block : ∀ j<9, Nat.Prime j → ¬Nat.Prime (98-j) := by decide +kernel
  intro a b pa pb e
  by_contra! small
  exact block b small pb (by rwa [show 98-b=a by omega])

def small19 (s : ℕ) : Bool :=
  [2,3,5,7,11,13,17,19].any fun j => decide (j≤s ∧ Nat.Prime j ∧ Nat.Prime (s-j))

private theorem checked19 : ∀ i : Fin 34, small19 (98+2*i.val)=true := by decide +kernel

theorem sharpLeft (hp : p.Prime) (hq : 2≤q) (lt : q<p) (bad : ¬q.Prime)
    (ev : (p+q)%2=0) (clear : EarlierClear (p+q) q) :
    83≤p := by
  obtain ⟨lo,nine,_,odd⟩ := rightRange hp hq lt bad ev clear
  by_contra! small
  have h := checked19 ⟨(p+q-98)/2,by omega⟩
  change small19 (98+2*((p+q-98)/2))=true at h
  rw [show 98+2*((p+q-98)/2)=p+q by omega] at h
  obtain ⟨j,mem,e⟩ := List.any_eq_true.mp h
  obtain ⟨le,pj,pi⟩ := of_decide_eq_true e
  have := clear _ j pi pj (by omega)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  have possible : q=17 ∨ q=19 := by omega
  rcases possible with rfl|rfl <;> exact bad (by decide)

theorem example83 : Nat.Prime 83 ∧ ¬Nat.Prime 15 ∧ EarlierClear 98 15 := by
  refine ⟨by decide,by decide,?_⟩
  have block : ∀ j<15, Nat.Prime j → ¬Nat.Prime (98-j) := by decide +kernel
  intro a b pa pb e
  by_contra! small
  exact block b small pb (by rwa [show 98-b=a by omega])

/-- A sufficient interface, allowing a changed encoding at each step.
Only the right-composite case with p>q needs a special repair routine. -/
structure Jobs (M : Machine k) (s : Fin k) (C : ℕ → ℕ → Config k → Prop) : Prop where
  boot : ∃ p q t x, AtPair M s C p q t x
  finish : ∀ {p q t x}, AtPair M s C p q t x → p≤q → ¬(p.Prime ∧ q.Prime) →
    Halt M x ∨ Next M s C p q t
  left : ∀ {p q t x}, AtPair M s C p q t x → q<p → ¬p.Prime → Next M s C p q t
  right : ∀ {p q t x}, AtPair M s C p q t x → q<p → p.Prime → ¬q.Prime →
    98≤p+q → 83≤p → 9≤q → q%2=1 → Next M s C p q t
  win : ∀ {p q t x}, AtPair M s C p q t x → p.Prime → q.Prime → Next M s C p q t

theorem Jobs.derive (j : Jobs M s C) : BlankSpec M s := by
  obtain ⟨p,q,t,x,start⟩ := j.boot
  refine criterion ?_ start
  intro a b u y h
  by_cases good : a.Prime ∧ b.Prime
  · exact .inr (j.win h good.1 good.2)
  by_cases le : a≤b
  · exact (j.finish h le good).imp (fun f => ⟨h.endOfRow le good,f⟩) id
  have lt : b<a := by omega
  by_cases left : a.Prime
  · have right : ¬b.Prime := fun hb => good ⟨left,hb⟩
    obtain ⟨lo,nine,_,odd⟩ := rightRange left h.right lt right h.even h.clear
    have hp := sharpLeft left h.right lt right h.even h.clear
    exact .inr (j.right h lt left right lo hp nine odd)
  exact .inr (j.left h lt left)

theorem submitGoal {M : Machine 17} {C : ℕ → ℕ → Config 17 → Prop}
    (j : Jobs M 0 C) : Rows.PublicGoal := Rows.matchesGoal.mpr ⟨M,j.derive⟩

end TM17.Reach
#print axioms TM17.Reach.rightRange
#print axioms TM17.Reach.example98
#print axioms TM17.Reach.sharpLeft
#print axioms TM17.Reach.example83
#print axioms TM17.Reach.submitGoal
