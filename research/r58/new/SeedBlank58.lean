import SeedBudget58
import SeedCount58
/-! On a complete blank-prefix trajectory, charge a middle interval of
rows. This applies even if unintended configurations can occur before
the designated startup or between prescribed updates. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Goldbach18.Seed58
open Seed57 Seed54 Seed55 Seed56 Rise56 Cross49 Finset
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q a b n d u v : ℕ}
  {x y : A k} {L : Logs k} {i j : ℤ} {c : Zone}

variable {m B J : ℕ} {s : Fin k}

lemma blank_rows (h : Spec M s o z) (hm : 0 < m)
    (g : run M (blank s) n = some (pair o (2+4*m) 2)) :
    ∃ u, u ≤ n ∧ run M (pair o (2+2*m) 2) u = some (pair o (2+4*m) 2) := by
  have v := valid h
  obtain ⟨b,_,boot⟩ := h.boot
  rcases advance v (a:=2) le_rfl m with ⟨i,l,low,stop⟩|⟨t,mid⟩
  · have out : run M (blank s) (b+i) = some (output z l) := by
      rw [run_add,boot]
      exact stop
    obtain ⟨_,_,e⟩ := after (v.stops _) out g
    obtain ⟨_,q⟩ := finish v (2+4*m) 2 (by omega) le_rfl e (v.stops _)
    have := Unit51.length_eq q
    omega
  have seen : run M (blank s) (b+t) = some (pair o (2+2*m) 2) := by
    rw [run_add,boot]
    exact mid
  obtain ⟨u,_,f⟩ := ascends v (w:=m-1) (by omega) le_rfl (by omega) le_rfl
    (by omega) g seen
  rw [Nat.add_sub_cancel] at f
  have full : run M (blank s) (b+t+u) = some (pair o (2+4*m) 2) := by
    rw [run_add,seen]
    exact f
  refine ⟨u,?_,f⟩
  by_contra! e
  obtain ⟨r,eq⟩ := Nat.exists_eq_add_of_le (show n ≤ b+t+u by omega)
  rw [eq,run_add,g] at full
  exact no_loop v (by omega : 1 ≤ 2+4*m) (by decide : 2 ≤ 2) ⟨r,by omega,full⟩

theorem finite_prefix (h : Spec M s o z) (hm : 0 < m) (le : B ≤ m)
    (g : run M (blank s) n = some (pair o (2+4*m) 2)) :
    (m-(2+4*m).primeCounting*(B+1).primeCounting)*((2+2*m)*B) ≤ n := by
  obtain ⟨u,hi,f⟩ := blank_rows h hm g
  rw [show 2+4*m=2+2*m+2*m by omega] at f
  have r := rows (valid h) (a:=2+2*m) (m:=m) (by omega) (B:=B) (by omega) f
  rw [show 2+2*m+2*m=2+4*m by omega] at r
  exact r.trans hi

theorem blank_cost (h : Spec M s o z) (hm : 0 < m) (le : B ≤ m)
    (count : 2*((2+4*m).primeCounting*(B+1).primeCounting) ≤ m)
    (g : run M (blank s) n = some (pair o (2+4*m) 2)) :
    m*m*B ≤ n := by
  let P := (2+4*m).primeCounting*(B+1).primeCounting
  have lp : 2*P ≤ m := count
  apply le_trans _ (finite_prefix h hm le g)
  calc
    _ ≤ 2*(m-P)*m*B := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = (m-P)*(2*m*B) := by ring
    _ ≤ (m-P)*((2+2*m)*B) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))

def logScale (m : ℕ) := Nat.log 2 m / 256

theorem blank_prefix :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∀ (k : ℕ) (M : Machine k) (s o z : Fin k),
      Spec M s o z → ∀ n : ℕ,
      run M (Goldbach18.blank s) n = some (pair o (2+4*m) 2) →
      m*m*(logScale m * Nat.log 2 (logScale m)) ≤ n := by
  obtain ⟨K,upper⟩ := chebyshev
  refine ⟨2^(256*(K+2)),?_⟩
  intro m hi k M s o z h n g
  have hm : 0 < m := (Nat.pow_pos (by decide : 0 < 2)).trans_le hi
  have e := Nat.le_log_of_pow_le (by decide : 2 ≤ 2) hi
  have hi' : K+2 ≤ logScale m := by unfold logScale;omega
  have power : 2^(256*logScale m) ≤ m :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by unfold logScale;omega)).trans
      (Nat.pow_log_le_self 2 hm.ne')
  exact blank_cost h hm (probe_le power) (sparse upper hi' power) g

end Goldbach18.Seed58
#print axioms Goldbach18.Seed58.finite_prefix
#print axioms Goldbach18.Seed58.blank_prefix

