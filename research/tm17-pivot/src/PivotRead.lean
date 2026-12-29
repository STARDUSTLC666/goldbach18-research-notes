import PivotSpec
/-! Positive witnesses are readable at three-mark configurations,
and unbounded returns to state D are sufficient for the equivalence. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace TM17.Pivot
variable {p q n a b k : ℕ}

def marks (n b : ℕ) : Config 17 :=
  (3,fun i => decide (i= -(n:ℤ)-5 ∨ i= -(n:ℤ)-4 ∨ i= -(b:ℤ)-2))

theorem firstHit (hp : 2≤p) (hq : 3≤q) (yes : Remaining p q) :
    ∃ a b t, a.Prime ∧ b.Prime ∧ a+b=p+q ∧ q≤b ∧
      (∀ x y : ℕ, x.Prime → y.Prime → x+y=p+q → q≤y → b≤y) ∧
      ∀ r, Go machine t (point p q [] r) (accepted a b [] r) := by
  induction p using Nat.strong_induction_on generalizing q with
  | ind p ih =>
    by_cases ok : p.Prime ∧ q.Prime
    · exact ⟨p,q,bothTime p q,ok.1,ok.2,rfl,le_rfl,fun _ _ _ _ _ h => h,doublePrime ok.1 ok.2 []⟩
    have large : 3≤p := by
      by_contra! small
      obtain ⟨a,b,ha,hb,e,le⟩ := yes
      have := ha.two_le
      exact ok ⟨(show a=p by omega) ▸ ha,(show b=q by omega) ▸ hb⟩
    obtain ⟨i,_,step⟩ := decline hp hq ok []
    obtain ⟨a,b,j,ha,hb,e,lo,m,f⟩ :=
      ih (p-1) (by omega) (q:=q+1) (by omega) (by omega) ((remove hp ok).mp yes)
    refine ⟨a,b,i+j,ha,hb,by omega,by omega,?_,fun r => (step r).plus (f r)⟩
    intro x y hx hy sum range
    apply m x y hx hy (by omega)
    by_contra! small
    exact ok ⟨(show x=p by omega) ▸ hx,(show y=q by omega) ▸ hy⟩

theorem rowMarks (hn : 6≤n) (he : Even n) (yes : Has n) :
    ∃ a b t, a.Prime ∧ b.Prime ∧ a+b=n ∧ 3≤b ∧
      (∀ x y : ℕ, x.Prime → y.Prime → x+y=n → b≤y) ∧
      run machine (view (lane n [])) t=some (marks n b) := by
  obtain ⟨a,b,t,ha,hb,e,lo,m,f⟩ :=
    firstHit (p:=n-3) (q:=3) (by omega) (by decide) ((start hn).mpr yes)
  refine ⟨a,b,t,ha,hb,by omega,lo,?_,?_⟩
  · intro x y hx hy sum
    apply m x y hx hy (by omega)
    obtain ⟨h,hk⟩ := he
    have := hy.two_le
    rcases hx.eq_two_or_odd with two|odd <;> omega
  have g := iterate_sound (f (more []))
  have z : AllZero (more []) := allZero_zero _ allZero_nil
  change run machine (view (lane n (more []))) t=_ at g
  rw [padded n z,sparse] at g
  rw [g]
  apply congrArg some
  refine Prod.ext rfl ?_
  funext i
  simp only [marks,decide_eq_decide]
  omega

theorem milestone (past : ∀ j≤k, Has (6+2*j)) :
    ∃ a b t, a.Prime ∧ b.Prime ∧ a+b=6+2*k ∧ 3≤b ∧
      (∀ x y : ℕ, x.Prime → y.Prime → x+y=6+2*k → b≤y) ∧
      39+k≤t ∧ run machine initial t=some (marks (6+2*k) b) := by
  obtain ⟨t,ht,h⟩ := stage triple (k:=k) (fun j hj => past j (by omega))
  obtain ⟨a,b,u,ha,hb,e,lo,m,f⟩ :=
    rowMarks (by omega : 6≤6+2*k) ⟨3+k,by omega⟩ (past k le_rfl)
  change 39+k≤t at ht
  refine ⟨a,b,t+u,ha,hb,e,lo,m,by omega,?_⟩
  change run machine initial t=some (view (lane (6+2*k) [])) at h
  rw [run_add,h]
  exact f

theorem returnD :
    (∀ n : ℕ, 4≤n → Even n → Has n) ↔
    ∀ h, ∃ t c, h≤t ∧ run machine initial t=some c ∧ c.1=3 := by
  constructor
  · intro all h
    obtain ⟨a,b,t,_,_,_,_,_,large,g⟩ := milestone (k:=h)
      (fun j _ => all (6+2*j) (by omega) ⟨3+j,by omega⟩)
    exact ⟨t,_,by omega,g,rfl⟩
  intro hits
  apply tripleEquiv.mpr
  intro a u lt eq
  obtain ⟨n,_,_,_,b,g⟩ := least ⟨lt,eq⟩
  obtain ⟨t,c,h,f,e⟩ := hits a
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
  have after (j : ℕ) : ∃ b, run machine initial (a+j)=some (phase n b) := by
    induction j with
    | zero => exact ⟨b,g⟩
    | succ j ih =>
      obtain ⟨d,k⟩ := ih
      refine ⟨!d,?_⟩
      rw [←Nat.add_assoc,run_add,k]
      exact changes _ _
  obtain ⟨d,k⟩ := after i
  rw [k] at f
  cases Option.some.inj f
  cases d
  · exact (show (1:Fin 17)≠3 by decide) e
  exact (show (12:Fin 17)≠3 by decide) e

end TM17.Pivot
#print axioms TM17.Pivot.firstHit
#print axioms TM17.Pivot.rowMarks
#print axioms TM17.Pivot.milestone
#print axioms TM17.Pivot.returnD
