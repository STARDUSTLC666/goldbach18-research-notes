import SeedRate57
import SeedBatch56
/-! Accumulate ordinary-step costs over every interval free of a trigger.
No assumption on the rest of the row, or on eventual halting, is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Goldbach18.Seed57
open Seed54 Seed55 Seed56 Rise56 Cross49 Finset
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q a b n d u v : ℕ}
  {x y : A k} {L : Logs k} {i j : ℤ} {c : Zone}

def Fee (k N i : ℕ) :=
  if i.Prime then bound k (N-i) - (2*N+5)
  else min (bound k i) (bound k (N-i)) - (2*i+2)

lemma above (k N i : ℕ) : extra k N i ≤ Fee k N i := by
  unfold extra Fee bound
  split <;> simp

theorem local_step (v : Valid M o z) (hk : 7 ≤ k) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (bad : ¬ (p.Prime ∧ q.Prime)) :
    ∃ n, run M (pair o p q) n=some (pair o (p-1) (q+1)) ∧
      2*p+2+(if p.Prime then 2*q+3 else 0)+Fee k (p+q) p ≤ n := by
  obtain ⟨n,pos,g⟩ := (v.updates p q hp hq).2 bad
  have rate := down_rate v hk hp hq (by omega) (by omega) (by omega) (by omega) g
  refine ⟨n,g,?_⟩
  unfold Fee
  rw [show p+q-p=q by omega]
  by_cases pr : p.Prime
  · have basic := prime_step v pr hq (by omega) (by omega) pos g
    have right := rate.resolve_left (fun h => h.1 pr)
    rw [ite_eq_left pr,ite_eq_left pr]
    omega
  have basic := changed g (by omega) (by omega)
  rw [ite_eq_right pr,ite_eq_right pr]
  omega

def Clear (p q a : ℕ) := ∀ i, a < i → i ≤ p → ¬ (i.Prime ∧ (p+q-i).Prime)

theorem accumulate (v : Valid M o z) (hk : 7 ≤ k)
    (ha : 1 ≤ a) (hq : 2 ≤ q) (le : a ≤ p) (sum : p+q=a+b) (no : Clear p q a) :
    ∃ n, run M (pair o p q) n=some (pair o a b) ∧
      charge p q + ∑ i ∈ Ioc a p, Fee k (p+q) i ≤ charge a b + n := by
  induction p generalizing q with
  | zero => omega
  | succ p ih =>
    rcases eq_or_lt_of_le le with e|e
    · subst a
      have beq : b=q := by omega
      subst b
      exact ⟨0,rfl,by simp⟩
    have start := no (p+1) e le_rfl
    rw [show p+1+q-(p+1)=q by omega] at start
    obtain ⟨t,g,paid⟩ := local_step v hk (p:=p+1) (by omega) hq start
    have tail : Clear p (q+1) a := by
      intro i l r
      rw [show p+(q+1)=p+1+q by omega]
      exact no i l (by omega)
    obtain ⟨n,u,rest⟩ := ih (q:=q+1) (by omega) (by omega) (by omega) tail
    refine ⟨t+n,by rw [run_add,g];exact u,?_⟩
    have split : Ioc a (p+1) = insert (p+1) (Ioc a p) := by
      ext i
      simp only [mem_Ioc,mem_insert]
      omega
    rw [charge_next (by omega),split,sum_insert (by simp)]
    rw [show p+(q+1)=p+1+q by omega] at rest
    omega

theorem segment (v : Valid M o z) (hk : 7 ≤ k)
    (ha : 1 ≤ a) (hq : 2 ≤ q) (le : a ≤ p) (sum : p+q=a+b) (no : Clear p q a)
    (g : run M (pair o p q) n=some (pair o a b)) :
    charge p q + ∑ i ∈ Ioc a p, Fee k (p+q) i ≤ charge a b + n := by
  obtain ⟨t,g',fee⟩ := accumulate v hk ha hq le sum no
  rwa [unique_time v (by omega) hq g g']

end Goldbach18.Seed57
#print axioms Goldbach18.Seed57.above
#print axioms Goldbach18.Seed57.accumulate
#print axioms Goldbach18.Seed57.segment

