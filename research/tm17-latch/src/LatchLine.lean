import LatchSeed
/-! The first left prime is decisive. A composite right term
reaches O0 without crossing the divider. -/
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace TM17.Latch
variable {n p q k : ℕ}

def peak : ℕ → ℕ
  | 0 => 0
  | p+1 => if (p+1).Prime then p+1 else peak p
def A (n : ℕ) := peak (n-3)
def C (n : ℕ) := n-A n
def Good (n : ℕ) := (C n).Prime
instance instGood (n : ℕ) : Decidable (Good n) := inferInstanceAs (Decidable (C n).Prime)

theorem peakInfo (hp : 3≤p) :
    (peak p).Prime ∧ 3≤peak p ∧ peak p≤p ∧
      ∀ x, x.Prime → x≤p → x≤peak p := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    cases p with
    | zero => omega
    | succ p =>
      rw [peak]
      split
      · rename_i a
        exact ⟨a,hp,le_rfl,fun _ _ h => h⟩
      rename_i a
      have h3 : 3≤p := by
        by_contra! no
        exact a ((show 3=p+1 by omega) ▸ Nat.prime_three)
      obtain ⟨h,lo,hi,m⟩ := ih p (by omega) h3
      refine ⟨h,lo,by omega,?_⟩
      intro x hx le
      exact m x hx (by by_contra! g;exact a ((show x=p+1 by omega) ▸ hx))

theorem data (hn : 6≤n) :
    (A n).Prime ∧ 3≤A n ∧ 3≤C n ∧ A n+C n=n ∧
      ∀ x, x.Prime → x≤n-3 → x≤A n := by
  obtain ⟨a,b,c,d⟩ := peakInfo (p:=n-3) (by omega)
  unfold C A
  exact ⟨a,b,by omega,by omega,d⟩

theorem descend (hp : 3≤p) (q : ℕ) :
    ∃ t, ∀ r, Go machine t (point p q [] r) (point (peak p) (p+q-peak p) [] r) := by
  induction p using Nat.strong_induction_on generalizing q with
  | ind p ih =>
    cases p with
    | zero => omega
    | succ p =>
      rw [peak]
      split
      · rw [show p+1+q-(p+1)=q by omega]
        exact ⟨0,fun _ => Go.refl _ _⟩
      rename_i a
      have h3 : 3≤p := by
        by_contra! no
        exact a ((show 3=p+1 by omega) ▸ Nat.prime_three)
      obtain ⟨t,g⟩ := ih p (by omega) h3 (q+1)
      rw [show p+1+q=p+(q+1) by omega]
      exact ⟨leftTime (p+1)+t,fun r =>
        (leftComposite (by omega) a q [] r).plus (g r)⟩

theorem arrive (hn : 6≤n) :
    ∃ t, ∀ r, Go machine t (lane n r) (point (A n) (C n) [] r) := by
  have f := descend (p:=n-3) (by omega) 3
  rw [show n-3+3=n by omega] at f
  exact f

theorem row (hn : 6≤n) (he : 2∣n) (yes : Good n) :
    ∃ t, 0<t ∧ ∀ r, Go machine t (lane n (more r)) (lane (n+2) r) := by
  obtain ⟨a,_,c,s,_⟩ := data hn
  obtain ⟨t,g⟩ := arrive hn
  obtain ⟨i,hi,f⟩ := success a yes c (by omega) []
  rw [show A n+C n-1=n+2-3 by omega] at f
  exact ⟨t+i,by omega,fun r => (g (more r)).plus (f r)⟩

theorem blocked (hn : 6≤n) (no : ¬Good n) :
    ∃ t, 0<t ∧ ∀ r, Go machine t (lane n r) (output (A n) (C n) [] r) := by
  obtain ⟨a,_,c,_,_⟩ := data hn
  obtain ⟨t,g⟩ := arrive hn
  exact ⟨t+stopTime (A n) (C n),by unfold stopTime;omega,
    fun r => (g r).plus (rightStop a (by omega) no [] r)⟩
def fuel : ℕ → Bits → Bits
  | 0,r => r
  | k+1,r => more (fuel k r)

/-- Arbitrary outer bits can follow the k fixed-length blocks. -/
theorem rows (hn : 6≤n) (he : 2∣n) (yes : ∀ j<k, Good (n+2*j)) :
    ∃ t, k≤t ∧ ∀ r, Go machine t (lane n (fuel k r)) (lane (n+2*k) r) := by
  induction k generalizing n with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero]
    exact ⟨0,le_rfl,fun r => Go.refl _ _⟩
  | succ k ih =>
    obtain ⟨i,hi,first⟩ := row hn he (yes 0 (by omega))
    have rest (j : ℕ) (hj : j<k) : Good (n+2+2*j) := by
      rw [show n+2+2*j=n+2*(j+1) by omega]
      exact yes (j+1) (by omega)
    obtain ⟨j,hj,last⟩ := ih (n:=n+2) (by omega) (by omega) rest
    rw [show n+2*(k+1)=n+2+2*k by omega]
    exact ⟨i+j,by omega,fun r => (first _).plus (last r)⟩

theorem blanks (k : ℕ) : AllZero (fuel k []) := by
  induction k with
  | zero => exact allZero_nil
  | succ k ih => exact allZero_zero 2 ih

theorem padded (n : ℕ) {r : Bits} (h : AllZero r) :
    view (lane n r) = view (lane n []) := by
  refine Prod.ext rfl ?_
  funext i
  cases i with
  | negSucc j => rfl
  | ofNat j =>
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
    | j+7 => exact (h j).trans (allZero_nil j).symm

theorem reachLane (hn : 6≤n) (he : 2∣n) (yes : ∀ j<k, Good (n+2*j)) :
    ∃ t, k≤t ∧ run machine (view (lane n [])) t=some (view (lane (n+2*k) [])) := by
  obtain ⟨t,le,path⟩ := rows hn he yes
  have a := iterate_sound (path [])
  rw [padded _ (blanks k)] at a
  exact ⟨t,le,a⟩

end TM17.Latch
#print axioms TM17.Latch.descend
#print axioms TM17.Latch.row
#print axioms TM17.Latch.blocked
#print axioms TM17.Latch.reachLane
