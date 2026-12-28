import SeedScan57
import SeedJoint57
/-! A genuine Spec witness where all even first arguments at least four
take only 2p+4 steps.  Thus a lower bound superlinear on every sufficiently
large coprime composite pair is false for general state counts. -/
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
namespace Goldbach18.Seed57.Fast
open Cross49 Rise56

theorem follow {p q : ℕ} (hp : 1 ≤ p) (h : ¬(4 ≤ p ∧ p%2=0)) {y : Config 28}
    (rest : reaches board28 (pair 14 p q) y) : reaches board28 (pair 21 p q) y := by
  obtain ⟨n,_,g⟩ := rest
  exact ⟨2*p+4+n,by omega,by rw [run_add,fallback p q hp h];exact g⟩

theorem rules : pairRules board28 21 := by
  intro p q hp hq
  by_cases choose : 4 ≤ p ∧ p%2=0
  · have np : ¬p.Prime := by
      intro pr
      rcases pr.eq_two_or_odd with a|a <;> omega
    exact ⟨fun hit => (np hit.1).elim,fun _ =>
      ⟨2*p+4,by omega,fast p q choose.1 choose.2⟩⟩
  exact ⟨fun hit => follow (by omega) choose (merged p q hp hq hit),
    fun no => follow (by omega) choose (missed p q hp hq no)⟩

theorem units (q : ℕ) : run board28 (pair 21 1 q) 8 = some (output 18 (q+1)) := by
  rw [show (8:ℕ)=2*1+4+2 by decide,run_add,fallback 1 q le_rfl (by decide)]
  exact two_step (M:=board28) (e:=14) (m:=17) (z:=18) rfl rfl q

theorem spec : Spec board28 16 21 18 where
  sep := by decide
  boot := ⟨35,by decide,boot⟩
  rules := rules
  boundary := fun q _ => ⟨8,by decide,units q⟩
  halt := output_halt rfl

theorem exact_time (p q n : ℕ) (hp : 4 ≤ p) (hq : 2 ≤ q) (even : p%2=0) :
    run board28 (pair 21 p q) n = some (pair 21 (p-1) (q+1)) ↔ n=2*p+4 := by
  constructor
  · intro step
    exact unique_time (valid spec) (by omega) hq step (fast p q hp even)
  rintro rfl
  exact fast p q hp even

theorem adjacent (B : ℕ) :
    ∃ p q, B < p ∧ 4 ≤ p ∧ q=p+1 ∧ p.Coprime q ∧ ¬p.Prime ∧ ¬q.Prime ∧
      ∀ n, run board28 (pair 21 p q) n = some (pair 21 (p-1) (q+1)) ↔ n=p+q+3 := by
  let p := 6*(B+1)+2
  have hp : 4 ≤ p := by unfold p;omega
  have even : p%2=0 := by unfold p;omega
  have np : ¬p.Prime := by
    intro pr
    rcases pr.eq_two_or_odd with a|a <;> omega
  have nq : ¬(p+1).Prime := third _ (by omega) (Nat.dvd_of_mod_eq_zero (by unfold p;omega))
  refine ⟨p,p+1,by unfold p;omega,hp,rfl,?_,np,nq,?_⟩
  · exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  intro n
  rw [exact_time p (p+1) n hp (by omega) even,show 2*p+4=p+(p+1)+3 by omega]

end Goldbach18.Seed57.Fast
#print axioms Goldbach18.Seed57.Fast.spec
#print axioms Goldbach18.Seed57.Fast.exact_time
#print axioms Goldbach18.Seed57.Fast.adjacent

