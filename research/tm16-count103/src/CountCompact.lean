import CountSingle
/-! Choose the least safe even composite gap for the proven
overhead bound. The gap is O(n^(4/3)) and the running time O(n^5). -/
set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace TM17.Three.Count.Compact
variable {n m t : ℕ}

def safe (n m : ℕ) := 1≤m ∧ 3*totalBound n < cubic m

instance (n m : ℕ) : Decidable (safe n m) := by unfold safe;infer_instance

theorem enough (n : ℕ) : safe n (scale n) := by
  have b := dominates n
  unfold divisor at b
  exact ⟨large n,by omega⟩

def index (n : ℕ) := Nat.find (show ∃ m, safe n m from ⟨_,enough n⟩)
def gap (n : ℕ) := 2*(index n+1)
def unitCost (n : ℕ) := cubic (index n)/3

theorem minimal (n : ℕ) : IsLeast {m | safe n m} (index n) := by
  unfold index
  refine ⟨Nat.find_spec _,fun _ h => Nat.find_min' _ h⟩

theorem shorter (n : ℕ) : gap n ≤ longGap n := by
  have e : index n ≤ scale n := (minimal n).2 (enough n)
  unfold gap longGap
  omega

theorem bounds (hn : 4 ≤ n) :
    (gap n)^3 ≤ 6*totalBound n ∧ totalBound n < unitCost n ∧ unitCost n ≤ 2*totalBound n := by
  have s : safe n (index n) := (minimal n).1
  have big : 94 ≤ totalBound n := by
    have h : 32 ≤ localBound n := by unfold localBound;omega
    have z := Nat.mul_le_mul hn h
    unfold totalBound
    omega
  have high : 3 ≤ index n := by
    by_contra! low
    have h := s.2
    have small : index n = 1 ∨ index n = 2 := by have := s.1;omega
    rcases small with e|e <;> rw [e] at h <;> norm_num [cubic] at h <;> omega
  obtain ⟨j,e⟩ : ∃ j, index n=j+3 := ⟨index n-3,by omega⟩
  have prev : cubic (j+2) ≤ 3*totalBound n := by
    by_contra! a
    have b : index n ≤ j+2 := (minimal n).2 (show safe n (j+2) from ⟨by omega,a⟩)
    omega
  have a : gap n ^ 3 + 4*(j+2) + 44 = 2*cubic (j+2) := by
    unfold gap cubic
    rw [e];ring
  have b : cubic (index n) + (4*j^3+36*j^2+86*j+36) = 2*cubic (j+2) := by
    unfold cubic
    rw [e];ring
  have h := s.2
  have dv := evenExact (index n)
  unfold unitCost
  omega

theorem price (n : ℕ) : unitCost n=extra (gap n) := by
  unfold unitCost gap
  have h := evenExact (index n)
  omega

theorem timed (hn : 4≤n) : At n (gap n) t ↔ t=overhead n + unitCost n * count n := by
  have h : safe n (index n) := (minimal n).1
  rw [price]
  exact exactTime hn (by unfold gap;omega) (composite (index n) h.1)

theorem readCount (hn : 4≤n) (a : At n (gap n) t) :
    t/unitCost n=(pairs n).length := by
  have b := (bounds hn).2.1
  rw [(timed hn).mp a,Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt ((totalUpper hn).trans_lt b),Nat.zero_add]
  rfl

theorem countMax (n : ℕ) : count n ≤ n-3 := by
  suffices ∀ m q, (good m q).length ≤ m from this _ _
  intro m q
  induction m generalizing q with
  | zero => exact le_rfl
  | succ m ih =>
    have a := ih (q+1)
    rw [good]
    split
    · rw [List.length_cons];omega
    omega

theorem compact (hn : 4≤n) :
    ∃! t, At n (gap n) t ∧ t/unitCost n=(pairs n).length ∧
      t ≤ totalBound n * (1+2*(n-3)) := by
  have h := (timed hn).mpr rfl
  refine ⟨_,⟨h,readCount hn h,?_⟩,fun _ g => (timed hn).mp g.1⟩
  calc
    _ ≤ totalBound n + (2*totalBound n)*(n-3) :=
      Nat.add_le_add (totalUpper hn) (Nat.mul_le_mul (bounds hn).2.2 (countMax n))
    _ = _ := by ring

end TM17.Three.Count.Compact
#print axioms TM17.Three.Count.Compact.minimal
#print axioms TM17.Three.Count.Compact.bounds
#print axioms TM17.Three.Count.Compact.compact
