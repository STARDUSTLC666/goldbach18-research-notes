import SeedRow57
/-! Pointwise charges for arbitrary trigger-free chains. The bound
retains both least factors and needs neither coordinate composite. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Goldbach18.Seed58
open Seed57 Seed54 Seed55 Seed56 Rise56 Cross49 Finset
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q a b n d u v : ℕ}
  {x y : A k} {L : Logs k} {i j : ℤ} {c : Zone}

variable {m N H : ℕ}

def overhead (k : ℕ) := if 7 ≤ k then 1 else 10

def weightAt (k N p : ℕ) := Nat.log k (min p.minFac (N-p).minFac)

def totalWeight (k N a m : ℕ) := ∑ i ∈ range m, weightAt k N (a+1+i)

lemma weighted_le (h : weighted k p n) (hp : 2 ≤ p) (hk : 2 ≤ k) :
    p*(Nat.log k p.minFac - overhead k) ≤ n := by
  by_cases big : 7 ≤ k
  · have f := h.bound_le hp big
    rw [bound,ite_eq_left (by omega)] at f
    rwa [overhead,ite_eq_left big,Nat.mul_sub,Nat.mul_one]
  have coef : 5*k ≤ (k-1)^2*10 := by interval_cases k <;> decide
  have low := Nat.le_of_dvd (by omega : 0 < p) (Nat.minFac_dvd p)
  have e := Nat.mul_le_mul_right k (show p+4*p.minFac ≤ 5*p by omega)
  rw [mul_right_comm 5] at e
  have e' := Nat.mul_le_mul_right p coef
  rw [mul_right_comm _ 10,Nat.mul_assoc ((k-1)^2) p 10] at e'
  have pos : 0 < (k-1)^2 := by omega
  have price : p*Nat.log k p.minFac ≤ n+p*10 := by
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [Nat.mul_add]
    unfold weighted at h
    omega
  rw [overhead,ite_eq_right big,Nat.mul_sub]
  omega

lemma paid (v : Valid M o z) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (lp : H ≤ p) (lq : H ≤ q) (sum : p+q=N)
    (g : run M (pair o p q) n=some (pair o (p-1) (q+1))) :
    H*weightAt k N p ≤ n+H*overhead k := by
  have cut : H*(weightAt k N p - overhead k) ≤ n := by
    rw [weightAt,show N-p=q by omega]
    rcases Seed57.descent v hp hq (by omega) (by omega) (by omega) (by omega) g with
      ⟨_,l⟩|r
    · exact (Nat.mul_le_mul lp (Nat.sub_le_sub_right
        (Nat.log_mono_right (min_le_left _ _)) _)).trans (weighted_le l hp (alphabet v))
    exact (Nat.mul_le_mul lq (Nat.sub_le_sub_right
      (Nat.log_mono_right (min_le_right _ _)) _)).trans (weighted_le r hq (alphabet v))
  rw [Nat.mul_sub] at cut
  omega

theorem chain (v : Valid M o z) (ha : 1 ≤ a) (high : a+m+2 ≤ N)
    (lo : H ≤ a+1) (hi : H ≤ N-(a+m))
    (clear : Clear (a+m) (N-(a+m)) a) :
    ∃ n, run M (pair o (a+m) (N-(a+m))) n=some (pair o a (N-a)) ∧
      H*totalWeight k N a m ≤ n+H*overhead k*m := by
  induction m with
  | zero => exact ⟨0,rfl,by simp [totalWeight]⟩
  | succ m ih =>
    let p := a+(m+1)
    let q := N-p
    have p0 : p=a+1+m := by unfold p;omega
    have qp : q=N-p := rfl
    have q0 : p+q=N := by unfold q p;omega
    have np : ¬(p.Prime ∧ q.Prime) := by
      have h := clear p (by omega) le_rfl
      rw [show a+(m+1)+(N-(a+(m+1)))=N by omega] at h
      exact h
    obtain ⟨t,_,first⟩ := (v.updates p q (by omega) (by omega)).2 np
    have cost := paid v (H:=H) (by omega) (by omega) (by omega) (by omega) q0 first
    have smaller : Clear (a+m) (N-(a+m)) a := by
      intro i l h
      rw [show a+m+(N-(a+m))=a+(m+1)+(N-(a+(m+1))) by omega]
      exact clear i l (by omega)
    obtain ⟨s,rest,c⟩ := ih (by omega) (by omega) smaller
    refine ⟨t+s,?_,?_⟩
    · change run M (pair o p q) _ = _
      rw [run_add,first,show p-1=a+m by omega,show q+1=N-(a+m) by omega]
      exact rest
    rw [totalWeight,sum_range_succ,Nat.mul_add,←p0,Nat.mul_succ]
    unfold totalWeight at c
    omega

end Goldbach18.Seed58
#print axioms Goldbach18.Seed58.paid
#print axioms Goldbach18.Seed58.chain

