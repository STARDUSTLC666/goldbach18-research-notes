import DenseBlock
/-! Finite prefixes of the right-hand word. The time depends on the
row numbers alone. All proofs are uniform in both external tape tails. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace TM17.Dense.Queue

def elapsed (n k : ℕ) : ℕ :=
  match k with
  | 0 => 0
  | i+1 => cost n + elapsed (n+2) i

def Good (n k : ℕ) := ∀ i : ℕ, i<k → Has (n+2*i)
def FirstBad (k : ℕ) := Good 4 k ∧ ¬Has (4+2*k)
def stamp (k : ℕ) := 3+elapsed 4 (k+1)

def init (u : ℕ) (r : Bits) : Tape 17 :=
  R 0 (one u []) (false::false::false::false::r)

def EndAt (M : Machine 17) (x : Config 17) (t : ℕ) :=
  ∃ y, run M x t=some y ∧ step M y=none

variable {n k i t u : ℕ} {x : Config 17} {M : Machine 17}

theorem boot (u : ℕ) (r : Bits) : Go machine 3 (init u r) (gate (one (u+2) []) r) := rfl

theorem recordAdd (n k d : ℕ) (r : Bits) :
    record n (k+d) r=record n k (record (n+2*k) d r) := by
  induction k generalizing n with
  | zero => rw [Nat.zero_add,Nat.mul_zero,Nat.add_zero];rfl
  | succ k ih =>
    rw [Nat.succ_add,record,record,ih,show n+2+2*k=n+2*(k+1) by omega]

theorem elapsedAdd (n k d : ℕ) :
    elapsed n (k+d)=elapsed n k + elapsed (n+2*k) d := by
  induction k generalizing n with
  | zero => rw [Nat.zero_add,Nat.mul_zero,Nat.add_zero,elapsed, Nat.zero_add]
  | succ k ih =>
    rw [Nat.succ_add,elapsed,elapsed,ih,show n+2+2*k=n+2*(k+1) by omega,Nat.add_assoc]

theorem lower (n k : ℕ) : 2*k≤elapsed n k := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    specialize ih (n+2)
    rw [elapsed,cost]
    omega

theorem before (hn : 4≤n) (ok : Good n k) (l : Bits) :
    ∃ m, ∀ r, Go machine (elapsed n k) (gate l (record n k r)) (gate m r) := by
  induction k generalizing n l with
  | zero => exact ⟨l,fun _ => rfl⟩
  | succ k ih =>
    obtain ⟨v,f⟩ := accepted hn (ok 0 (by omega)) l
    have tail : Good (n+2) k := by
      intro j hj
      rw [show n+2+2*j=n+2*(j+1) by omega]
      exact ok _ (by omega)
    obtain ⟨m,g⟩ := ih (by omega : 4≤n+2) tail v
    exact ⟨m,fun r => (f _).plus (g r)⟩

theorem prefixPath (ok : Good 4 k) (u : ℕ) :
    ∃ m, ∀ r, Go machine (3+elapsed 4 k) (init u (record 4 k r)) (gate m r) := by
  obtain ⟨m,h⟩ := before (le_refl 4) ok (one (u+2) [])
  exact ⟨m,fun r => (boot u _).plus (h r)⟩

theorem prefixEnd (bad : FirstBad k) (u : ℕ) (r : Bits) :
    EndAt machine (view (init u (record 4 (k+1) r))) (stamp k) := by
  obtain ⟨m,h⟩ := prefixPath bad.1 u
  rw [recordAdd,stamp,elapsedAdd,show elapsed (4+2*k) 1=cost (4+2*k) by rfl,
    ←Nat.add_assoc]
  exact ⟨_,iterate_sound ((h _).plus
    (rejected (by omega : 4≤4+2*k) bad.2 m r)),halt _ _ _⟩

theorem endIff :
    EndAt M x t ↔ run M x t≠none ∧ run M x (t+1)=none := by
  change (∃ y, run M x t=some y ∧ step M y=none) ↔
    _ ∧ (run M x t).bind (step M)=none
  cases run M x t <;> simp

theorem earlier (alive : run M x t≠none) (small : i≤t) : run M x i≠none := by
  intro h
  rw [show t=i+(t-i) by omega,run_add,h] at alive
  exact alive rfl

theorem unique (f : EndAt M x t) (g : EndAt M x u) : t=u := by
  rcases lt_trichotomy t u with less | eq | greater
  · exact (earlier (endIff.mp g).1 less (endIff.mp f).2).elim
  · exact eq
  exact (earlier (endIff.mp f).1 greater (endIff.mp g).2).elim

theorem prefixSafe (ok : Good 4 k) (u : ℕ) (r : Bits) (ht : t≤3+elapsed 4 k) :
    run machine (view (init u (record 4 k r))) t≠none := by
  obtain ⟨m,h⟩ := prefixPath ok u
  exact earlier (by rw [iterate_sound (h r)];simp) ht

end TM17.Dense.Queue
#print axioms TM17.Dense.Queue.boot
#print axioms TM17.Dense.Queue.before
#print axioms TM17.Dense.Queue.prefixEnd
#print axioms TM17.Dense.Queue.prefixSafe
