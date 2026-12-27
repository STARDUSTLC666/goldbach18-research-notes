import Base
/-!
Dynamics of the concrete 18-state machine, conditional only on its ordinary pair
law. No assumption is made about intermediate pairs or first return times.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
namespace New18

def Represents (n : ℕ) := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n=p+q
def GB := ∀ n : ℕ, n%2=0 → 4≤n → Represents n
def NoRepeat := ∀ i j : ℕ, i < j → run step blank i ≠ run step blank j
def FirstBad (n : ℕ) := n%2=0 ∧ 4≤n ∧ ¬Represents n ∧
  ∀ k, k<n → k%2=0 → 4≤k → Represents k

theorem boot : run step blank 26 = pair 2 2 := by decide +kernel

def unitM (q : ℕ) : Conf := ⟨.M,[true],true,false::w (q+1)⟩
def unitF (q : ℕ) : Conf := ⟨.F,[true,true],false,w (q+1)⟩

theorem unit_one (q : ℕ) : step (pair 1 q) = unitM q := rfl
theorem unit_two (q : ℕ) : step (unitM q) = unitF q := rfl
theorem unit_three (q : ℕ) : step (unitF q) = unitM q := rfl

theorem unit_steps (q : ℕ) :
    run step (pair 1 q) 1 = unitM q ∧ run step (pair 1 q) 2 = unitF q ∧
    run step (pair 1 q) 3 = unitM q := ⟨rfl,rfl,rfl⟩

theorem unit_cycle (q k : ℕ) :
    run step (pair 1 q) (2*k+1) = unitM q ∧
    run step (pair 1 q) (2*k+2) = unitF q := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [Nat.mul_succ]
    have m : run step (pair 1 q) (2*k+2+1) = unitM q := by
      rw [run,ih.2,unit_three]
    exact ⟨m,by rw [run,m,unit_two]⟩

theorem unit_tail (q k : ℕ) :
    run step (pair 1 q) (k+1) = unitM q ∨ run step (pair 1 q) (k+1) = unitF q := by
  rcases (by omega : k=2*(k/2) ∨ k=2*(k/2)+1) with h|h
  · left
    exact (show k+1=2*(k/2)+1 by omega) ▸ (unit_cycle q (k/2)).1
  right
  rw [show k+1=2*(k/2)+2 by omega]
  exact (unit_cycle q (k/2)).2

theorem after_unit_not_O {s t q : ℕ} (u : run step blank s = pair 1 q) (lt : s<t) :
    (run step blank t).s ≠ .O := by
  rw [show t=s+(t-s-1+1) by omega,run_add,u]
  rcases unit_tail q (t-s-1) with h|h <;> rw [h] <;> intro e <;> cases e

theorem repeat_at_unit {t q : ℕ} (u : run step blank t = pair 1 q) :
    run step blank (t+1) = run step blank (t+3) := by
  rw [run_add,run_add step blank t 3,u]
  rfl

theorem unit_repeats {t q : ℕ} (u : run step blank t = pair 1 q) : ¬ NoRepeat :=
  fun nr => nr (t+1) (t+3) (by omega) (repeat_at_unit u)

/-- A witness x+y may lie below an earlier successful decomposition. Either
case guarantees a merge; no first-return assumption enters the argument. -/
theorem merge_from (o : Ordinary) {x y : ℕ} (hx : x.Prime) (hy : y.Prime)
    (k q : ℕ) (sum : y=k+q) (hq : 2≤q) :
    Pos (pair (x+k) q) (pair (x+y) 2) := by
  induction k generalizing q with
  | zero =>
    rw [Nat.zero_add] at sum
    subst q
    exact o.2 _ _ hx hy
  | succ k ih =>
    by_cases a : (x+(k+1)).Prime ∧ q.Prime
    · rw [show x+y=x+(k+1)+q by omega]
      exact o.2 _ _ a.1 a.2
    have h := hx.two_le
    apply onward (o.1 _ _ (by omega) hq a)
    rw [show x+k.succ-1=x+k by omega]
    exact weaken (ih (q+1) (by omega) (by omega))

theorem next_layer (o : Ordinary) {n : ℕ} (good : Represents n) :
    Pos (pair (n-2) 2) (pair n 2) := by
  obtain ⟨x,y,hx,hy,rfl⟩ := good
  have h := hy.two_le
  rw [show x+y-2=x+(y-2) by omega]
  exact merge_from o hx hy (y-2) 2 (by omega) (by decide)

theorem fail_down (o : Ordinary) (p q : ℕ) (hp : 1≤p) (hq : 2≤q)
    (bad : ¬Represents (p+q)) : Go (pair p q) (pair 1 (p+q-1)) := by
  induction p generalizing q with
  | zero => omega
  | succ p ih =>
    by_cases hz : p=0
    · rw [hz,show (0:ℕ).succ+q-1=q by omega]
      exact stay _
    have no : ¬(p.succ.Prime ∧ q.Prime) :=
      fun t => bad ⟨_,_,t.1,t.2,rfl⟩
    apply chain (weaken (o.1 _ _ (by omega) hq no))
    rw [Nat.succ_sub_one,show p.succ+q=p+(q+1) by omega]
    apply ih _ (by omega) (by omega)
    rwa [show p+(q+1)=p.succ+q by omega]

/-- Every even layer with all earlier layers represented is actually reached. -/
theorem reach_layer (o : Ordinary) {n : ℕ} (ev : n%2=0) (lo : 4≤n)
    (prev : ∀ k, k<n → k%2=0 → 4≤k → Represents k) :
    Go blank (pair (n-2) 2) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n=4
    · subst n; exact ⟨26,boot⟩
    have le : 4≤n-2 := by omega
    have lt : n-2<n := by omega
    have even : (n-2)%2=0 := by omega
    exact chain (ih _ lt even le (fun k l => prev k (by omega)))
      (weaken (next_layer o (prev _ lt even le)))

theorem first_bad_reaches_unit (o : Ordinary) {n : ℕ} (h : FirstBad n) :
    Go blank (pair 1 (n-1)) := by
  obtain ⟨ev,lo,no,prev⟩ := h
  apply chain (reach_layer o ev lo prev)
  have z : n-2+2=n := by omega
  have g := fail_down o (n-2) 2 (by omega) (by decide) (by rwa [z])
  rwa [z] at g

theorem first_bad_of_failure {n : ℕ} (ev : n%2=0) (lo : 4≤n) (h : ¬Represents n) :
    ∃ k, FirstBad k := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases prev : ∀ k, k<n → k%2=0 → 4≤k → Represents k
    · exact ⟨n,ev,lo,h,prev⟩
    by_contra no
    apply prev
    intro k lt even low
    by_contra bad
    exact no (ih k lt even low bad)

theorem exists_first_bad (ng : ¬GB) : ∃ n, FirstBad n := by
  by_contra no
  apply ng
  intro n ev lo
  by_contra bad
  exact no (first_bad_of_failure ev lo bad)

theorem forced_cycle (o : Ordinary) (ng : ¬GB) :
    ∃ n t, FirstBad n ∧ run step blank t = pair 1 (n-1) ∧
      run step blank (t+1) = run step blank (t+3) := by
  obtain ⟨n,h⟩ := exists_first_bad ng
  obtain ⟨t,e⟩ := first_bad_reaches_unit o h
  exact ⟨n,t,h,e,repeat_at_unit e⟩

/-- A repeat bounds the right side of every configuration by an earlier time. -/
theorem run_right_length (t : ℕ) : (run step blank t).r.length ≤ t := by
  have growth (x : Conf) : (step x).r.length ≤ x.r.length+1 := by
    have bound (v : Bool) : (push v x.r).length ≤ x.r.length+1 := by
      cases v <;> cases x.r <;> simp [push]
    unfold step
    cases action x.s x.h with
    | mk w a =>
      cases a with
      | mk b s =>
        cases b
        · exact bound w
        simp;omega
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    rw [run]
    exact (growth _).trans (Nat.succ_le_succ ih)

theorem pair_right_length (p q : ℕ) : (pair p q).r.length = p+q+2 := by
  simp [pair,w]
  omega

theorem repeat_prefix {i j : ℕ} (lt : i<j) (e : run step blank i = run step blank j)
    (t : ℕ) : ∃ k, k<j ∧ run step blank k = run step blank t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases h : t<j
    · exact ⟨t,h,rfl⟩
    obtain ⟨k,b,g⟩ := ih (i+(t-j)) (by omega)
    rw [run_add,e,←run_add,show j+(t-j)=t by omega] at g
    exact ⟨k,b,g⟩

theorem no_repeat_of_GB (o : Ordinary) (gb : GB) : NoRepeat := by
  intro i j lt e
  obtain ⟨t,a⟩ := reach_layer o (n:=2*j+4) (by omega) (by omega)
    (fun n _ => gb n)
  obtain ⟨k,f,u⟩ := repeat_prefix lt e t
  have l := run_right_length k
  rw [u,a,pair_right_length] at l
  omega

theorem from_blank (o : Ordinary) : NoRepeat ↔ GB := by
  refine ⟨?_,no_repeat_of_GB o⟩
  intro nr
  by_contra ng
  obtain ⟨_,_,_,e,_⟩ := forced_cycle o ng
  exact unit_repeats e nr

theorem periodic_from {i j t : ℕ} (lt : i<j) (e : run step blank i = run step blank j)
    (le : i≤t) (k : ℕ) : run step blank t = run step blank (t+k*(j-i)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have a := congrArg (fun x => run step x (t+k*(j-i)-i)) e
    change run step (run step blank i) _ = run step (run step blank j) _ at a
    rw [←run_add,←run_add,show i+(t+k*(j-i)-i)=t+k*(j-i) by omega,
      show j+(t+k*(j-i)-i)=t+(k+1)*(j-i) by rw [Nat.succ_mul];omega] at a
    exact ih.trans a

theorem safe_before_O (o : Ordinary) {i j t : ℕ} (lt : i<j) (le : i≤t)
    (h : (run step blank t).s=.O) : run step blank i ≠ run step blank j := by
  intro e
  have ng : ¬GB := fun gb => no_repeat_of_GB o gb i j lt e
  obtain ⟨_,s,_,u,_⟩ := forced_cycle o ng
  have a := periodic_from lt e le (s+1)
  have p := Nat.mul_le_mul_left (s+1) (by omega : 1≤j-i)
  have g : s < t+(s+1)*(j-i) := by omega
  exact after_unit_not_O u g ((congrArg Conf.s a.symm).trans h)

/-- The two-cycle starts immediately after a unit pair; no earlier repeat and
no fixed point can precede the second visit to M. -/
theorem first_repeat_at_unit (o : Ordinary) {t q : ℕ} (u : run step blank t = pair 1 q) :
    run step blank (t+1) = run step blank (t+3) ∧
    ∀ i j, i<j → j<t+3 → run step blank i ≠ run step blank j := by
  refine ⟨repeat_at_unit u,?_⟩
  intro i j lt hi
  by_cases l : i≤t
  · exact safe_before_O o lt l (by rw [u];rfl)
  rw [show i=t+1 by omega,show j=t+2 by omega,run_add,run_add step blank t 2,u]
  intro bad
  have no := congrArg Conf.s bad
  cases no

theorem unit_iff_first_bad (o : Ordinary) (q : ℕ) :
    Go blank (pair 1 q) ↔ FirstBad (q+1) := by
  constructor
  · rintro ⟨t,u⟩
    have ng : ¬GB := fun gb => unit_repeats u (no_repeat_of_GB o gb)
    obtain ⟨n,s,h,v,_⟩ := forced_cycle o ng
    have eq : s=t := by
      rcases lt_trichotomy s t with lt|e|gt
      · exact False.elim (after_unit_not_O v lt (by rw [u];rfl))
      · exact e
      exact False.elim (after_unit_not_O u gt (by rw [v];rfl))
    subst s
    have len := congrArg (fun x : Conf => x.r.length) (v.symm.trans u)
    change (pair 1 (n-1)).r.length = (pair 1 q).r.length at len
    rw [pair_right_length,pair_right_length] at len
    have lo := h.2.1
    rwa [show q+1=n by omega]
  intro h
  exact first_bad_reaches_unit o h

end New18
#print axioms New18.boot
#print axioms New18.reach_layer
#print axioms New18.from_blank
#print axioms New18.safe_before_O
#print axioms New18.unit_iff_first_bad
#print axioms New18.first_repeat_at_unit
