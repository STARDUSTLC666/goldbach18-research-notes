import DuoPair
/-! Exact two-mark launch. Removing both marks forces an unbounded left sweep. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5500
namespace TM17.Duo

def seed (n : ℕ) : Config 17 :=
  (15, fun i : ℤ => decide (i= -((n:ℤ)+3) ∨ i= -((n:ℤ)+2)))

def init (n k : ℕ) : Tape 17 :=
  ⟨15,zero (n+1) [true,true],false,zero (k+2) []⟩

theorem initial (n k : ℕ) : view (init n k) = seed n := by
  refine Prod.ext rfl ?_
  funext i
  unfold seed
  have pos (i : ℕ) : ¬((i:ℤ)= -((n:ℤ)+3) ∨ (i:ℤ)= -((n:ℤ)+2)) := by omega
  cases i with
  | ofNat j =>
    cases j with
    | zero =>
      symm
      apply decide_eq_false
      exact pos 0
    | succ j =>
      change (zero (k+2) [])[j]?.getD false = _
      rw [allZero_zero _ allZero_nil]
      symm
      apply decide_eq_false
      exact pos (j+1)
  | negSucc j =>
    apply Bool.eq_iff_iff.mpr
    change (zero (n+1) [true,true])[j]?.getD false = true ↔ decide _ = true
    rw [decide_eq_true_eq,read_rep]
    have mark (i : ℕ) : ([true,true][i]?).getD false = true ↔ i=0 ∨ i=1 := by
      cases i with
      | zero => simp
      | succ i => cases i <;> simp
    rw [mark]
    simp only [Bool.false_eq_true, and_false, false_or]
    omega

theorem bootstrap {n : ℕ} (hn : 3≤n) (k : ℕ) :
    Go table (2*n+10) (init n k) (point (n-2) 2 [] (zero k [])) := by
  let r := zero k []
  have u : Go table 5 (init n k)
      (L 14 (true::stack (n-1) []) (field 1 r)) := by
    unfold stack
    rw [show n-1+1=n by omega]
    rfl
  have v := u.plus (cross (n-1) [] (field 1 r))
  exact (v.plus (launch (by omega : 2≤n-1) _ _)).time (by omega)

theorem start {n : ℕ} (hn : 6≤n) (k : ℕ) :
    run table (seed n) (2*n+10) = some (view (point (n-2) 2 [] (zero k []))) := by
  rw [←initial n k]
  exact iterate_sound (bootstrap (by omega : 3≤n) k)

def drift (k : ℕ) : Tape 17 := ⟨14,[],false,one k [true,false,true,true]⟩

theorem unseeded (k : ℕ) :
    run table (blank 15) (7+k) = some (view (drift k)) := by
  rw [←view_vacant]
  apply iterate_sound
  change Go table (7+k) (vacant 15) (drift k)
  induction k with
  | zero => rfl
  | succ k ih =>
    exact ih.plus (show Go table 1 (drift k) (drift (k+1)) from rfl)

end TM17.Duo
#print axioms TM17.Duo.initial
#print axioms TM17.Duo.start
#print axioms TM17.Duo.unseeded
