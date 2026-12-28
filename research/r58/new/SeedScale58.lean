import SeedEndpoint58
/-! State-independent estimates in terms of the actual row parameter
and of the actual terminal output. Logarithms are binary floors. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Goldbach18.Seed58
variable {a b d m l : ℕ}

def scale (m : ℕ) := m*m*(Nat.log 2 m * Nat.log 2 (Nat.log 2 m))

lemma log_factor (e : a ≤ 2^d*b) : Nat.log 2 a ≤ d + Nat.log 2 b := by
  have lt := Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) b)
    (by positivity : 0 < 2^d)
  have up : a < 2^(d+Nat.log 2 b+1) := by
    rw [Nat.add_assoc,pow_add]
    exact e.trans_lt lt
  have := Nat.log_lt_of_lt_pow' (by omega) up
  omega

lemma conversion (hi : 512 ≤ logScale m) :
    scale m ≤ 1024*(m*m*probes (logScale m)) := by
  have first : Nat.log 2 m ≤ 512*logScale m := by unfold logScale at *; omega
  have near := log_factor (a:=Nat.log 2 m) (d:=9) (b:=logScale m) first
  have e : 9 ≤ Nat.log 2 (logScale m) := Nat.le_log_of_pow_le (by decide) hi
  have second : Nat.log 2 (Nat.log 2 m) ≤ 2*Nat.log 2 (logScale m) := by omega
  exact (Nat.mul_le_mul_left (m*m) (Nat.mul_le_mul first second)).trans
    (le_of_eq (by unfold probes;ring))

lemma scale_le (hi : 512 ≤ logScale m) (le : l ≤ 8*m) : scale l ≤ 256*scale m := by
  have large : 3 ≤ Nat.log 2 m := by unfold logScale at hi;omega
  have step := log_factor (d:=3) (a:=l) (b:=m) le
  have first : Nat.log 2 l ≤ 2*Nat.log 2 m := by omega
  have near := log_factor (d:=1) (a:=Nat.log 2 l) (b:=Nat.log 2 m) first
  have e : 1 ≤ Nat.log 2 (Nat.log 2 m) := Nat.le_log_of_pow_le (by decide) (by omega)
  have second : Nat.log 2 (Nat.log 2 l) ≤ 2*Nat.log 2 (Nat.log 2 m) := by omega
  exact (Nat.mul_le_mul (Nat.mul_le_mul le le) (Nat.mul_le_mul first second)).trans
    (le_of_eq (by unfold scale;ring))

theorem growth :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → 512 ≤ logScale m ∧
      ∀ (k : ℕ) (M : Machine k) (s o z : Fin k), Spec M s o z → ∀ n : ℕ,
        run M (blank s) n = some (pair o (2+4*m) 2) → scale m ≤ 1024*n := by
  obtain ⟨N,unif⟩ := blank_prefix
  refine ⟨N+2^(256*512),?_⟩
  intro m hm
  have pow : 2^(256*512) ≤ m := (Nat.le_add_left _ _).trans hm
  have le := Nat.le_log_of_pow_le (by decide : 2 ≤ 2) pow
  have high : 512 ≤ logScale m := by unfold logScale;omega
  refine ⟨high,?_⟩
  intro k M s o z h n g
  exact (conversion high).trans
    (Nat.mul_le_mul_left _ (unif m ((Nat.le_add_right _ _).trans hm) k M s o z h n g))

theorem terminal_growth :
    ∃ L : ℕ, ∀ l : ℕ, L ≤ l →
      ∀ (k : ℕ) (M : Machine k) (s o z : Fin k), Spec M s o z → ∀ n : ℕ,
        run M (blank s) n = some (output z l) → scale l ≤ 262144*n := by
  obtain ⟨N,unif⟩ := growth
  refine ⟨4*N+16,?_⟩
  intro l hl k M s o z h n g
  let m := (l-3)/4
  obtain ⟨big,cost⟩ := unif m (by unfold m;omega)
  obtain ⟨t,le,u⟩ := must_pass h (m:=m) (by unfold m;omega) g
  have bound := cost k M s o z h t u
  have comp := scale_le (l:=l) big (by unfold m;omega)
  omega

end Goldbach18.Seed58
#print axioms Goldbach18.Seed58.growth
#print axioms Goldbach18.Seed58.terminal_growth

