import LatchMerge
/-! Three marks suffice for any even start n≥6.
The first truncated trial has divisor two. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace TM17.Latch
open Split (sweepCost passCost trialCost)
def seed (n : ℕ) : Config 17 :=
  (3,fun i => decide (i= -(n:ℤ)-3 ∨ i= -(n:ℤ)-2 ∨ i= -5))
def seedTime (n : ℕ) := n*n+3*n-15

theorem sparse (p q : ℕ) :
    view (accepted p q [] (more [])) =
      (3, fun i : ℤ => decide (i= -(p:ℤ)-q-5 ∨ i= -(p:ℤ)-q-4 ∨ i= -(q:ℤ)-2)) := by
  refine Prod.ext rfl ?_
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  cases i with
  | ofNat j =>
    cases j with
    | zero =>
      change false=true ↔ _
      simp
      omega
    | succ j =>
      change (zero 3 [])[j]?.getD false=true ↔ _
      rw [allZero_zero _ allZero_nil]
      simp
      omega
  | negSucc j =>
    change (zero (q+1) (true::zero (p+1) [true,true]))[j]?.getD false=true ↔ _
    have d (k : ℕ) : ([true,true])[k]?.getD false=true ↔ k<2 := by
      match k with
      | 0 | 1 => decide
      | k+2 => exact iff_of_false (by change false=true → False;decide) (by omega)
    have e (k : ℕ) : (true::zero (p+1) [true,true])[k]?.getD false=true ↔
        k=0 ∨ k=p+2 ∨ k=p+3 := by
      cases k with
      | zero => simp
      | succ k =>
        change (zero (p+1) [true,true])[k]?.getD false=true ↔ _
        rw [read_rep,d]
        simp
        omega
    rw [read_rep,e]
    simp
    omega

theorem viewSeed (n : ℕ) (hn : 6≤n) :
    view (accepted (n-5) 3 [] (more []))=seed n := by
  rw [sparse]
  refine Prod.ext rfl ?_
  funext i
  simp only [seed,decide_eq_decide]
  omega

theorem costOdd (t : ℕ) (h : t%2=1) : sweepCost 1 t+2=t*t+10*t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    match t with
    | 0 => contradiction
    | 1 => decide
    | t+2 =>
      have e : t%2=1 := by omega
      have u := ih t (by omega) e
      rw [sweepCost,sweepCost,ite_eq_left e,ite_eq_right (by omega : (t+1)%(1+1)≠1)]
      rw [show (t+1)%(1+1)=0 by omega]
      simp only [Nat.add_mul,Nat.mul_add]
      omega

theorem cost (n : ℕ) (hn : 6≤n) (he : 2∣n) :
    4+restoreTime (n-5) 3 1=seedTime n := by
  obtain ⟨t,rfl⟩ : ∃ t,n=t+5 := ⟨n-5,by omega⟩
  have e : t%2=1 := by omega
  have u := costOdd t e
  unfold restoreTime seedTime rewindTime
  rw [show t+5-5=t by omega]
  change 4+(trialCost (0+1) t+_+_)=_
  rw [trialCost,ite_eq_left e]
  unfold passCost
  simp only [Nat.add_mul,Nat.mul_add,Nat.zero_add]
  symm
  apply Nat.sub_eq_of_eq_add
  omega

theorem launch (n : ℕ) (hn : 6≤n) (he : 2∣n) :
    run machine (seed n) (seedTime n)=some (view (lane n [])) := by
  obtain ⟨x,hx,bx,_,_,f⟩ := restore (n-5) (by decide : 3≤3) (by omega) []
  have g := (reload (n-5) (by decide : 3≤3) [] []).plus (f [])
  rw [show x=1 by omega,cost n hn he,show n-5+3-1=n-3 by omega] at g
  rw [←viewSeed n hn]
  exact iterate_sound g

theorem six : run machine (seed 6) 39=some (view (lane 6 [])) :=
  launch 6 le_rfl (by decide)

end TM17.Latch
#print axioms TM17.Latch.sparse
#print axioms TM17.Latch.launch
#print axioms TM17.Latch.six
