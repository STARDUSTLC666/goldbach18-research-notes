import RiseLog56
/-! The lower bound already applies to the single prescribed merge.
Both arguments can vary, and the larger argument can be on either side. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace Goldbach18.Rise56
open Seed56 Cross49
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q r s n C : ℕ}

theorem merge (v : Valid M o z) (hp : p.Prime) (hq : q.Prime) :
    ∃! t, run M (pair o p q) t=some (pair o (p+q) 2) ∧ 0<t ∧
      (∀ m, (p+q+3)*m≤t+4*deficit k m) ∧
      (p+q+3)*Nat.log k (p+q+3)≤t+4*(p+q+3) := by
  have a := hp.two_le
  have b := hq.two_le
  obtain ⟨t,pos,g⟩ := (v.updates p q a b).1 ⟨hp,hq⟩
  exact ⟨t,⟨g,pos,all_steps v a b (by omega) le_rfl (by omega) g,
    general v a b (by omega) le_rfl (by omega) g⟩,
    fun _ f => unique_time v (by omega) b f.1 g⟩

theorem threshold (v : Valid M o z) (hp : 2≤p) (hq : 2≤q) (hr : 1 ≤ r) (hs : 2 ≤ s)
    (big : p+q<r+s) (g : run M (pair o p q) n=some (pair o r s))
    (lo : 4*deficit k (C+1)<p+q+3) : C*(p+q+3)<n := by
  have h := all_steps v hp hq hr hs big g (C+1)
  rw [Nat.mul_succ,Nat.mul_comm (p+q+3) C] at h
  omega

theorem either_side (v : Valid M o z) (hp : p.Prime) (hq : q.Prime)
    (lo : 4*deficit k (C+1)<p+q+3) :
    ∃ n m, run M (pair o p q) n=some (pair o (p+q) 2) ∧
      run M (pair o q p) m=some (pair o (p+q) 2) ∧
      C*(p+q+3)<n ∧ C*(p+q+3)< m := by
  have a := hp.two_le
  have b := hq.two_le
  obtain ⟨n,u,_⟩ := (merge v hp hq).exists
  obtain ⟨m,w,_⟩ := (merge v hq hp).exists
  rw [Nat.add_comm q p] at w
  refine ⟨n,m,u,w,threshold v a b (by omega) le_rfl (by omega) u lo,?_⟩
  rw [Nat.add_comm p q]
  exact threshold v b a (by omega) le_rfl (by omega) w (by omega)

theorem unbounded (v : Valid M o z) (hq : q.Prime) (C B : ℕ) :
    ∃ p, B<p ∧ p.Prime ∧ ∃ n m, run M (pair o p q) n=some (pair o (p+q) 2) ∧
      run M (pair o q p) m=some (pair o (p+q) 2) ∧
      C*(p+q+3)<n ∧ C*(p+q+3)< m := by
  obtain ⟨p,u,pr⟩ := Nat.exists_infinite_primes (B+4*deficit k (C+1)+1)
  exact ⟨p,by omega,pr,either_side v pr hq (by omega)⟩

end Goldbach18.Rise56
#print axioms Goldbach18.Rise56.merge
#print axioms Goldbach18.Rise56.threshold
#print axioms Goldbach18.Rise56.either_side
#print axioms Goldbach18.Rise56.unbounded
