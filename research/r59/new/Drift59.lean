import DirectedCount58
import PowersExact58
/-! The signed displacement on a deterministic run over ones.
An erasing or undefined instruction is made a stationary fixed point. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Goldbach18.Drift59
open Function Seed55 Twin33 Cross48 Strip58
variable {k : ℕ} {M : Machine k} {s t : Fin k}

def follow (M : Machine k) (s : Fin k) : Fin k :=
  match act M s true with
  | some (true,_,t) => t
  | _ => s

def speed (M : Machine k) (s : Fin k) : ℤ :=
  match act M s true with
  | some (true,d,_) => dir d
  | _ => 0

def travel (M : Machine k) (s : Fin k) : ℕ → ℤ
  | 0 => 0
  | n+1 => speed M s + travel M (follow M s) n

lemma speedBound (M : Machine k) (s : Fin k) : -1 ≤ speed M s ∧ speed M s ≤ 1 := by
  unfold speed
  split
  · simp only [dir]; split <;> omega
  omega

lemma bound (M : Machine k) (s : Fin k) (n : ℕ) :
    -↑n ≤ travel M s n ∧ travel M s n ≤ ↑n := by
  induction n generalizing s with
  | zero => simp [travel]
  | succ n ih =>
    rw [travel]
    have := speedBound M s
    specialize ih (follow M s)
    omega

theorem add (M : Machine k) (s : Fin k) (m n : ℕ) :
    travel M s (m+n) = travel M s m + travel M ((follow M)^[m] s) n := by
  induction m generalizing s with
  | zero => simp [travel]
  | succ m ih =>
    rw [Nat.succ_add,travel,travel,iterate_succ_apply,ih,add_assoc]

noncomputable def drift (M : Machine k) (s : Fin k) :=
  (travel M s (minimalPeriod (follow M) s)).natAbs

theorem rotate (M : Machine k) (s : Fin k) (h : s ∈ periodicPts (follow M)) (i : ℕ) :
    drift M ((follow M)^[i] s) = drift M s := by
  let p := minimalPeriod (follow M) s
  have u := add M s i p
  rw [Nat.add_comm,add,show (follow M)^[p] s = s from iterate_minimalPeriod] at u
  unfold drift
  rw [minimalPeriod_apply_iterate h]
  change (travel M ((follow M)^[i] s) p).natAbs = (travel M s p).natAbs
  exact congrArg Int.natAbs (by omega)

lemma size (M : Machine k) (s : Fin k) : drift M s ≤ minimalPeriod (follow M) s := by
  have := bound M s (minimalPeriod (follow M) s)
  unfold drift
  omega

lemma multiple (M : Machine k) (s : Fin k) (m : ℕ) :
    let p := minimalPeriod (follow M) s
    travel M s (p*m) = ↑m * travel M s p := by
  dsimp only
  induction m with
  | zero => simp [travel]
  | succ m ih =>
    rw [Nat.mul_succ,Nat.add_comm,add,iterate_minimalPeriod,ih]
    push_cast
    ring

end Goldbach18.Drift59
#print axioms Goldbach18.Drift59.rotate
#print axioms Goldbach18.Drift59.multiple
