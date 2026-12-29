import ForkTables
import ForkBound
/-! Lifting finite diagonal walks to the exact binary transition system.
Only the right-hand suffix has to supply space for the successful steps. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace TM17.Fork.Budget

variable {a : ℕ} {j : Labels a} {m : Machine a}
variable {p q d k : ℕ}

theorem Walk.execute (u : Walk p q d k) (w : Rules j m) (hp : 2≤p) :
    ∃ t, d≤t ∧ ∀ l r : Bits,
      Go m t (pair j p q l (zero (2*k) r)) (pair j (p+d) 1 l r) := by
  induction u with
  | finish => exact ⟨0,le_rfl,fun _ _ => rfl⟩
  | @pass p q d k ap aq big _ ih =>
    obtain ⟨t,ht,run⟩ := ih (by omega)
    refine ⟨successCost p q+t,by unfold successCost;omega,?_⟩
    intro l r
    rw [show 2*(k+1)=2*k+2 by omega,show p+(d+1)=p+1+d by omega]
    exact (success w ap aq big l (zero (2*k) r)).plus (run l r)
  | @fail p q d k fail lo _ ih =>
    obtain ⟨t,ht,run⟩ := ih (by omega)
    refine ⟨rejectCost p q+t,by unfold rejectCost;split <;> omega,?_⟩
    intro l r
    rw [show p+(d+1)=p+1+d by omega]
    exact (reject w hp lo fail l (zero (2*k) r)).plus (run l r)

theorem padded (j : Labels a) (p q : ℕ) (l : Bits) (n : ℕ) :
    view (pair j p q l (zero n [])) = view (pair j p q l []) := by
  apply Prod.ext
  · rfl
  funext i
  cases i with
  | negSucc => rfl
  | ofNat i =>
    cases i with
    | zero => rfl
    | succ i =>
      change (rep true (q+1) (zero 2 (zero n [])))[i]?.getD false =
        (rep true (q+1) (zero 2 []))[i]?.getD false
      apply Bool.eq_iff_iff.mpr
      rw [read_rep true,read_rep true,allZero_zero 2 (allZero_zero n allZero_nil),
        allZero_zero 2 allZero_nil]

theorem Walk.runToOne (u : Walk p q d k) (w : Rules j m) (hp : 2≤p) :
    ∃ t, d≤t ∧ ∀ l : Bits,
      run m (view (pair j p q l [])) t=some (view (pair j (p+d) 1 l [])) := by
  obtain ⟨t,le,g⟩ := u.execute w hp
  refine ⟨t,le,?_⟩
  intro l
  have h := iterate_sound (g l [])
  rwa [padded] at h

theorem finite (w : Rules j m) (hp : 2≤p) (hq : 1≤q) (hn : 6≤p+q) (he : 2∣p+q) :
    ∃ d k t, Walk p q d k ∧ p+d+1=p+q+2*k ∧ k≤q ∧ d<3*q ∧ d≤t ∧
      ∀ l : Bits, run m (view (pair j p q l [])) t=some (view (pair j (p+d) 1 l [])) := by
  obtain ⟨d,k,u⟩ := existsWalk hp hq hn he
  obtain ⟨t,le,g⟩ := u.runToOne w hp
  obtain ⟨e,b,c,_⟩ := u.bound hn he
  exact ⟨d,k,t,u,by omega,b,c,le,g⟩

theorem stops17 (u : Walk p q d k) (hp : 2≤p) (last : (p+d).Prime) :
    ∃ t, d≤t ∧ ∀ l, HaltAt table17 (view (pair j17 p q l [])) t := by
  obtain ⟨t,le,g⟩ := u.runToOne rules17 hp
  refine ⟨t+(Split.testTime (p+d)+4),by omega,?_⟩
  intro l
  refine ⟨view (endTape (p+d) l []),?_,rfl⟩
  rw [run_add,g l]
  exact iterate_sound (end17 last l [])

theorem repeats16 (u : Walk p q d k) (hp : 2≤p) (last : (p+d).Prime) :
    ∃ t, d≤t ∧ ∀ l, ∃ x, ∀ i, run table16 (view (pair j16 p q l [])) (t+2*i)=some x := by
  obtain ⟨t,le,g⟩ := u.runToOne rules16 hp
  refine ⟨t+(Split.testTime (p+d)+3),by omega,?_⟩
  intro l
  refine ⟨view (R (k:=16) 1 (true::true::false::one (p+d+1) (false::false::l)) (false::false::[])),fun i => ?_⟩
  rw [Nat.add_assoc,run_add,g l]
  exact iterate_sound (loop16 last l [] i)

end TM17.Fork.Budget
#print axioms TM17.Fork.Budget.Walk.execute
#print axioms TM17.Fork.Budget.finite
#print axioms TM17.Fork.Budget.stops17
#print axioms TM17.Fork.Budget.repeats16
