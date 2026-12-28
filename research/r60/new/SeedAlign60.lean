import SeedCarry60
/-! Two gapped streams can meet only through a genuine chain of
earlier stream starts. No predecessor information can be lost. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Goldbach18.Seed60
open Twin33 Seed54 Cross49 Rise56 Seed59 Unit50
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q a b n t u : ℕ}
  {x y : Config k} {i j : ℤ}


theorem through (v : Valid M o z) (ha : 1 ≤ a) {c : ℕ} (lo : a ≤ c) (hi : c ≤ p)
    (g : run M (stream o p) n=some y) (h : run M (stream o a) t=some y) :
    (∀ r, a < r → r ≤ p → ¬r.Prime) ∧
    ∃ l m, n=l+m+t ∧ (p-c)*(p+c+3) ≤ l ∧ (c-a)*(c+a+3) ≤ m ∧
      run M (stream o p) l=some (stream o c) ∧
      run M (stream o c) m=some (stream o a) := by
  obtain ⟨q,b,hq,hb,w⟩ := common g h
  have eq := w.equal_sum v (by omega) hq ha hb
  refine ⟨fun r low high pr => w.skip v (by omega) hq ha hb low high pr,?_⟩
  let N := p+q+n
  let Q := q+N.factorial
  let B := b+N.factorial
  let C := p+Q-c
  have quiet : Quiet p Q := silence hq (show p+q ≤ N by unfold N;omega)
  have q2 : 2 ≤ Q := by unfold Q;omega
  have mid : p+Q=c+C := by unfold C;omega
  have endsum : p+Q=a+B := by unfold Q B;omega
  obtain ⟨l,u,L⟩ := tariff v (by omega) q2 hi mid quiet
  obtain ⟨m,f,F⟩ := tariff v ha (by omega : 2 ≤ C) lo (by omega : c+C=a+B)
    (lower_quiet quiet hi mid)
  obtain ⟨x,r,s⟩ := w N.factorial
  have s' : run M (pair o p Q) (l+m+t)=some x := by
    rw [run_add,run_add,u]
    change (run M (pair o c C) m).bind _ = _
    rw [f]
    exact s
  have e : n=l+m+t := unique_time v (by omega) q2 r s'
  have bound : n ≤ Q := by
    have hN := Nat.self_le_factorial N
    unfold Q
    unfold N at *
    omega
  exact ⟨l,m,e,L,F,carry u mid (by omega),carry f (by omega) (by omega)⟩

theorem aligned (v : Valid M o z) (ha : 1 ≤ a) (le : a ≤ p)
    (g : run M (stream o p) n=some y) (h : run M (stream o a) t=some y) :
    (p-a)*(p+a+3)+t ≤ n ∧ run M (stream o p) (n-t)=some (stream o a) := by
  obtain ⟨_,l,m,e,L,_,u,f⟩ := through v ha le le_rfl g h
  refine ⟨by omega,?_⟩
  rw [show n-t=l+m by omega,run_add,u]
  exact f

theorem same_start (v : Valid M o z) (hp : 1 ≤ p)
    (g : run M (stream o p) n=some y) (h : run M (stream o p) t=some y) : n=t := by
  have := (aligned v hp le_rfl g h).1
  have := (aligned v hp le_rfl h g).1
  omega

theorem rewind (v : Valid M o z) (hp : 1 ≤ p) (ha : 1 ≤ a)
    (g : run M (stream o p) (n+u)=some y) (h : run M (stream o a) (t+u)=some y) :
    run M (stream o p) n=run M (stream o a) t := by
  rcases le_total a p with le|le
  · obtain ⟨l,f⟩ := aligned v ha le g h
    rw [show n=(n+u-(t+u))+t by omega,run_add,f]
    rfl
  obtain ⟨l,f⟩ := aligned v hp le h g
  rw [show t=(t+u-(n+u))+n by omega,run_add,f]
  rfl

end Goldbach18.Seed60
#print axioms Goldbach18.Seed60.through
#print axioms Goldbach18.Seed60.aligned
#print axioms Goldbach18.Seed60.same_start
#print axioms Goldbach18.Seed60.rewind
