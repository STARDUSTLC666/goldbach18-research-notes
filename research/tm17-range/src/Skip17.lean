import Cost17
/-! Exact steps saved by moving the separator through the upper half of
the trial interval. This is also a macro-step on the unmodified run. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace TM17.Next.Range
open Split (testTime trialCost passCost sweepCost)
variable {e t n k d : ℕ}

theorem full_time (hn : 2≤n) : time n (n-1)=testTime n := by
  rw [time,testTime,show n-(n-1)-1=0 by omega]
  rfl

theorem full_input (hn : 2≤n) (l r : Bits) :
    input n (n-1) l r=trial (n-2) 0 l r := by
  rw [input,show n-(n-1)-1=0 by omega]
  rfl

/-- Before the midpoint, a failed trial has not yet wrapped the residue. -/
theorem advance (h : t≤e) (l r : Bits) :
    Go machine (passCost (e+1) t+(e+t+5)) (trial (e+1) t l r) (trial e (t+1) l r) ∧
    trialCost (e+1) t = passCost (e+1) t+(e+t+5)+trialCost e (t+1) := by
  have m := Nat.mod_eq_of_lt (show t<e+2 by omega)
  have g := ColorCore.pass rules (e+1) t l r
  rw [m,show e+1-t=e-t+1 by omega] at g
  have y := ColorCore.retry rules t (e-t) (t+1) l r
  rw [show t+(e-t)=e by omega] at y
  exact ⟨(g.plus y).time (by omega),by rw [trialCost,m,ite_eq_right (by omega)];omega⟩

theorem stride (low : 1≤k) (hi : 2*k<n) (l r : Bits) :
    Go machine (2*k*(n+3-k)) (input n (n-k) l r) (input n (n-(k+1)) l r) ∧
    time n (n-k)=2*k*(n+3-k)+time n (n-(k+1)) := by
  let e := n-k-2
  let t := k-1
  have h : t≤e := by unfold t e;omega
  have k' : k=t+1 := by unfold t;omega
  have n' : n=e+t+3 := by unfold e t;omega
  have eq : passCost (e+1) t+(e+t+5)=2*k*(n+3-k) := by
    rw [passCost,straight (by omega),show n+3-k=e+5 by omega,k']
    ring
  have z := advance h l r
  rw [eq] at z
  unfold input time
  rw [show n-k-1=e+1 by omega,show n-(n-k)-1=t by omega,
    show n-(k+1)-1=e by omega,show n-(n-(k+1))-1=t+1 by omega]
  exact z

/-- 3 times the precise cost of the prefix through offset k. -/
def volume (n k : ℕ) := k*(k-1)*(3*n+10-2*k)

theorem volStep (low : 1≤k) (hi : 2*k<n) :
    volume n (k+1)=volume n k+3*(2*k*(n+3-k)) := by
  obtain ⟨a,ha⟩ : ∃ a,k=a+1 := ⟨k-1,by omega⟩
  obtain ⟨b,hb⟩ : ∃ b,n=2*a+b+3 := ⟨n-2*a-3,by omega⟩
  rw [volume,volume,show 3*n+10-2*(k+1)=4*a+3*b+15 by omega,
    show 3*n+10-2*k=4*a+3*b+17 by omega,show n+3-k=a+b+5 by omega,
    ha,Nat.add_sub_cancel,Nat.add_sub_cancel]
  ring

theorem skip (low : 1≤k) (hi : 2*k≤n+1) (hn : 2≤n) :
    ∃ s, 3*s=volume n k ∧ testTime n=s+time n (n-k) ∧
      ∀ l r, Go machine s (trial (n-2) 0 l r) (input n (n-k) l r) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases z : k=0
    · subst k
      refine ⟨0,by rw [volume];simp,by rw [Nat.zero_add,full_time hn],?_⟩
      intro l r
      rw [full_input hn]
      exact Go.refl _ _
    obtain ⟨s,t,c,g⟩ := ih (by omega) (by omega)
    have w := stride (k:=k) (n:=n) (by omega) (by omega)
    refine ⟨s+2*k*(n+3-k),?_,?_,fun l r => (g l r).plus (w l r).1⟩
    · rw [volStep (by omega) (by omega),Nat.mul_add,t]
    · rw [c,(w [] []).2,Nat.add_assoc]

theorem skipTwo (hn : 3≤n) :
    testTime n=2*n+4+time n (n-2) ∧
    ∀ l r, Go machine (2*n+4) (trial (n-2) 0 l r) (input n (n-2) l r) := by
  obtain ⟨s,eq,c,g⟩ := skip (k:=2) (n:=n) (by omega) (by omega) (by omega)
  rw [volume,show 2*(2-1:ℕ)=2 by decide] at eq
  rw [show s=2*n+4 by omega] at c g
  exact ⟨c,g⟩

theorem skipThree (hn : 5≤n) :
    testTime n=6*n+8+time n (n-3) ∧
    ∀ l r, Go machine (6*n+8) (trial (n-2) 0 l r) (input n (n-3) l r) := by
  obtain ⟨s,eq,c,g⟩ := skip (k:=3) (n:=n) (by omega) (by omega) (by omega)
  rw [volume,show 3*(3-1:ℕ)=6 by decide] at eq
  rw [show s=6*n+8 by omega] at c g
  exact ⟨c,g⟩

end TM17.Next.Range
#print axioms TM17.Next.Range.skip
#print axioms TM17.Next.Range.skipTwo
#print axioms TM17.Next.Range.skipThree
