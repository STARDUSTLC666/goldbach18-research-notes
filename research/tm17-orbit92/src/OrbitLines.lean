import OrbitBoot
/-! The arithmetic of the first admissible left prime is shared with
LatchLine. The physical lane, times and step proofs here are for Orbit. -/
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace TM17.Orbit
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

def scanTime : ℕ → ℕ
  | 0 => 0
  | p+1 => if (p+1).Prime then 0 else leftTime (p+1)+scanTime p
def row (n : ℕ) := input (n-3) 3
def scan (n : ℕ) := scanTime (n-3)
def rowTime (n : ℕ) := scan n + passTime (A n) (C n)
def time (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => time n i + rowTime (n+2*i)

theorem descend (hp : 3≤p) (q : ℕ) :
    run table (input p q) (scanTime p) = some (input (peak p) (p+q-peak p)) := by
  induction p using Nat.strong_induction_on generalizing q with
  | ind p ih =>
    cases p with
    | zero => omega
    | succ p =>
      rw [peak,scanTime]
      split
      · rw [show p+1+q-(p+1)=q by omega]
        rfl
      rename_i a
      have h3 : 3≤p := by
        by_contra! no
        exact a ((show 3=p+1 by omega) ▸ Nat.prime_three)
      rw [show p+1+q=p+(q+1) by omega,run_add,leftFail (by omega) a,Option.bind_some]
      exact ih p (by omega) h3 (q+1)

theorem arrive (hn : 6≤n) :
    run table (row n) (scan n) = some (input (A n) (C n)) := by
  have f := descend (p:=n-3) (by omega) 3
  rw [show n-3+3=n by omega] at f
  exact f

theorem advance (hn : 6≤n) (ok : Good n) :
    run table (row n) (rowTime n) = some (row (n+2)) := by
  obtain ⟨a,_,_,e,_⟩ := data hn
  have h := accept a ok
  rw [e,show n-1=n+2-3 by omega] at h
  rw [rowTime,run_add,arrive hn]
  exact h

theorem blocked (hn : 6≤n) (no : ¬Good n) :
    run table (row n) (scan n+rightTime (A n) (C n)) = some (input n 0) := by
  obtain ⟨a,_,b,e,_⟩ := data hn
  have h := rightFail a (by omega) no
  rw [e] at h
  rw [run_add,arrive hn]
  exact h

theorem rows (hn : 6≤n) (yes : ∀ j<k, Good (n+2*j)) :
    run table (row n) (time n k) = some (row (n+2*k)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [time,run_add,ih (fun j h => yes _ (by omega)),show n+2*(k+1)=n+2*k+2 by omega]
    exact advance (by omega) (yes k (by omega))

end TM17.Orbit
#print axioms TM17.Orbit.descend
#print axioms TM17.Orbit.advance
#print axioms TM17.Orbit.blocked
#print axioms TM17.Orbit.rows
