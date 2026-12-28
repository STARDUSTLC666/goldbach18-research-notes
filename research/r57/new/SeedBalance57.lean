import SeedKeys57
/-! A pointwise lower bound uniform over all orderings of the two
arguments, including arbitrary coprime composite inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Goldbach18.Seed57
open Seed54 Seed55 Seed56 Rise56 Cross49 Finset
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q a b n d u v : ℕ}
  {x y : A k} {L : Logs k} {i j : ℤ} {c : Zone}

variable {m r A : ℕ}

lemma bound_mono (m x r k : ℕ) (mx : m ≤ x) (rx : r ≤ x.minFac) :
    m*(Nat.log k r - (if 4 ≤ k then 1 else 3)) ≤ bound k x := by
  have le := Nat.mul_le_mul mx (Nat.sub_le_sub_right
    (Nat.log_mono_right (b:=k) rx) (if 4 ≤ k then 1 else 3))
  unfold bound
  rw [Nat.mul_sub x] at le
  by_cases h : 4 ≤ k
  · rw [ite_eq_left h,Nat.mul_one] at le
    simpa only [ite_eq_left h] using le
  rw [ite_eq_right h] at le
  simpa only [ite_eq_right h,Nat.mul_comm 3] using le

theorem balance (v : Valid M o z) (hp : 2 ≤ p) (hq : 2 ≤ q) (nq : ¬q.Prime)
    (ha : 1 ≤ a) (hb : 2 ≤ b) (sum : p+q=a+b) (drop : a < p)
    (g : run M (pair o p q) n=some (pair o a b)) :
    min p q * (Nat.log k (min p.minFac q.minFac) - (if 4 ≤ k then 1 else 3)) ≤ n := by
  rcases composite v hp hq ha hb sum drop nq g with ⟨_,h⟩|h
  · exact (bound_mono _ _ _ _ (min_le_left _ _) (min_le_left _ _)).trans h
  exact (bound_mono _ _ _ _ (min_le_right _ _) (min_le_right _ _)).trans h

def Expensive (M : Machine k) (o : Fin k) (A p q : ℕ) :=
  reaches M (pair o p q) (pair o (p-1) (q+1)) ∧
  ∀ a b n, 1 ≤ a → 2 ≤ b → p+q=a+b → a < p →
    run M (pair o p q) n=some (pair o a b) → A*(p+q+3) < n

theorem large_factors (v : Valid M o z) (hp : 2 ≤ p) (hq : 2 ≤ q) (nq : ¬q.Prime)
    (ratio : p+q+3 ≤ 4*min p q) (rough : k^(4*A+4) ≤ min p.minFac q.minFac) :
    Expensive M o A p q := by
  refine ⟨(v.updates _ _ hp hq).2 (fun h => nq h.2),?_⟩
  intro a b n ha hb sum drop g
  have cost := balance v hp hq nq ha hb sum drop g
  have r := Nat.le_log_of_pow_le (alphabet v) rough
  have low : 4*A+1 ≤ Nat.log k (min p.minFac q.minFac) - (if 4 ≤ k then 1 else 3) := by
    split <;> omega
  have c := (Nat.mul_le_mul_left (min p q) low).trans cost
  have e := Nat.mul_le_mul_left A ratio
  rw [show min p q*(4*A+1)=A*(4*min p q)+min p q by ring] at c
  omega

theorem both_orders (v : Valid M o z) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (np : ¬p.Prime) (nq : ¬q.Prime)
    (ratio : p+q+3 ≤ 4*min p q) (rough : k^(4*A+4) ≤ min p.minFac q.minFac) :
    Expensive M o A p q ∧ Expensive M o A q p := by
  refine ⟨large_factors v hp hq nq ratio rough,large_factors v hq hp np ?_ ?_⟩
  · rwa [min_comm,Nat.add_comm q p]
  rwa [min_comm]

end Goldbach18.Seed57
#print axioms Goldbach18.Seed57.balance
#print axioms Goldbach18.Seed57.both_orders

