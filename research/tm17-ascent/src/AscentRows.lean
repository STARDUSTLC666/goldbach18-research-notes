import AscentJoin
/-! Selection of the first left prime and the exact time of each
completed row. The selection proof adapts CascadeRows. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace TM17.Ascent

def pick : ℕ → ℕ
  | 0 => 0
  | n+1 => if (n+1).Prime then n+1 else pick n

def decline : ℕ → ℕ
  | 0 => 0
  | n+1 => if (n+1).Prime then 0 else downTime (n+1)+decline n

def row (n : ℕ) := pair (n-3) 3
def attempt (n : ℕ) := pair (pick (n-3)) (n-pick (n-3))

abbrev Good (n : ℕ) : Prop := (n-pick (n-3)).Prime
def rowTime (n : ℕ) := decline (n-3)+upTime (pick (n-3)) (n-pick (n-3))

def blockTime (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => blockTime n k+rowTime (n+4*k)

variable {n k : ℕ}

theorem maximal {p : ℕ} (hp : 3≤p) :
    3≤pick p ∧ pick p≤p ∧ (pick p).Prime ∧
    ∀ d, pick p<d → d≤p → ¬d.Prime := by
  match p with
  | 0 => omega
  | k+1 =>
    rw [pick]
    split
    · exact ⟨hp,le_rfl,by assumption,by intros;omega⟩
    · rename_i bad
      have ne : k+1≠3 := fun h => bad (h.symm ▸ (by decide : Nat.Prime 3))
      obtain ⟨a,b,c,d⟩ := maximal (by omega : 3≤k)
      refine ⟨a,by omega,c,?_⟩
      intro i gt le
      by_cases e : i=k+1
      · rw [e];exact bad
      exact d i gt (by omega)
termination_by p

theorem descend {p : ℕ} (hp : 3≤p) (q : ℕ) :
    Go board (decline p) (pair p q) (pair (pick p) (p+q-pick p)) := by
  match p with
  | 0 => omega
  | k+1 =>
    rw [pick,decline]
    by_cases ok : (k+1).Prime
    · rw [ite_eq_left ok,ite_eq_left ok,show k+1+q-(k+1)=q by omega]
      rfl
    · rw [ite_eq_right ok,ite_eq_right ok]
      have ne : k+1≠3 := fun h => ok (h.symm ▸ (by decide : Nat.Prime 3))
      have st := leftComposite hp ok q
      have en := descend (by omega : 3≤k) (q+1)
      rw [show k+(q+1)=k+1+q by omega] at en
      exact st.plus en
termination_by p

theorem arrives (hn : 6≤n) :
    Go board (decline (n-3)) (row n) (attempt n) := by
  have g := descend (by omega : 3≤n-3) 3
  rw [show n-3+3=n by omega] at g
  exact g

theorem nextRow (hn : 6≤n) (h : Good n) :
    Go board (rowTime n) (row n) (row (n+4)) := by
  obtain ⟨_,b,c,_⟩ := maximal (by omega : 3≤n-3)
  have g := cross c h
  rw [show pick (n-3)+(n-pick (n-3))=n by omega] at g
  exact (arrives hn).plus g

theorem lostRow (hn : 6≤n) (h : ¬Good n) :
    Go board (decline (n-3)+missTime (pick (n-3)) (n-pick (n-3)))
      (row n) (pair (n+1) 0) := by
  obtain ⟨_,b,c,_⟩ := maximal (by omega : 3≤n-3)
  have g := rightComposite c (by omega : 2≤n-pick (n-3)) h
  rw [show pick (n-3)+(n-pick (n-3))=n by omega] at g
  exact (arrives hn).plus g

theorem rows (hn : 6≤n) (good : ∀ i, i<k → Good (n+4*i)) :
    Go board (blockTime n k) (row n) (row (n+4*k)) := by
  induction k with
  | zero => rw [Nat.mul_zero,Nat.add_zero];rfl
  | succ k ih =>
    rw [blockTime,show n+4*(k+1)=n+4*k+4 by omega]
    have h := ih (fun i hi => good i (by omega))
    exact h.plus (nextRow (by omega) (good k (by omega)))

theorem blankRows (good : ∀ i, i<k → Good (6+4*i)) :
    run board (blank 0) (46+blockTime 6 k)=some (view (row (6+4*k))) := by
  rw [run_add,start,Option.bind_some]
  exact iterate_sound (rows (by decide) good)

end TM17.Ascent
#print axioms TM17.Ascent.maximal
#print axioms TM17.Ascent.nextRow
#print axioms TM17.Ascent.lostRow
#print axioms TM17.Ascent.blankRows
