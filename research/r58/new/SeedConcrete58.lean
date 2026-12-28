import SeedSlow58
import SeedShift57
/-! The hypotheses are realized on arbitrarily long segments consisting
entirely of composite pairs. Every update, including the first and the
last, is charged to the one actual trajectory. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Goldbach18.Seed58
open Seed57 Seed54 Seed55 Seed56 Rise56 Cross49 Finset
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q a b n d u v : ℕ}
  {x y : A k} {L : Logs k} {i j : ℤ} {c : Zone}

variable {m N T : ℕ}

theorem concrete (hk : 2 ≤ k) (A : ℕ) :
    ∃ W : ℕ, 0 < W ∧ ∀ m : ℕ, W ≤ m → ∀ B : ℕ,
    ∃ T, B < T ∧ 4*m < T ∧ AllComposite T m (2*m) ∧
    ∀ (M : Machine k) (o z : Fin k), Valid M o z →
      (∃ n, run M (pair o (T+2*m) (T-2*m)) n = some (pair o (T+m) (T-m))) ∧
      ∀ n, run M (pair o (T+2*m) (T-2*m)) n = some (pair o (T+m) (T-m)) →
        A*(2*T)*m < n := by
  obtain ⟨W,pos,S⟩ := slow hk A
  refine ⟨W,pos,?_⟩
  intro m wide B
  let T := (W+4*m+B+1).factorial
  have hT : W+4*m+B+1 ≤ T := Nat.self_le_factorial _
  have dv : W ∣ T := Nat.dvd_factorial pos (by omega)
  have cov : covers (2*m) T := fun _ h pr => Nat.dvd_factorial pr.pos (by omega)
  have big : 2*(2*m) < T := by omega
  have all : AllComposite T m (2*m) := by
    intro r l h
    have lo : 2 ≤ r := by omega
    exact ⟨(preserve big cov lo h _ (.inl rfl)).2,(preserve big cov lo h _ (.inr rfl)).2⟩
  refine ⟨T,by omega,by omega,all,?_⟩
  intro M o z v
  have clear := all.clear
  have base : T+m+m=T+2*m := by omega
  have last : 2*T-(T+m+m)=T-2*m := by omega
  have first : 2*T-(T+m)=T-m := by omega
  have c : Clear (T+m+m) (2*T-(T+m+m)) (T+m) := by rwa [last,base]
  obtain ⟨t,g,fee⟩ := S (2*T) (T+m) m (dvd_mul_of_dvd_right dv _) wide
    (by omega) (by omega) (by omega) (by omega) c M o z v
  rw [last,base,first] at g
  exact ⟨⟨t,g⟩,fun _ f => by rw [unique_time v (by omega) (by omega) f g];exact fee⟩

end Goldbach18.Seed58
#print axioms Goldbach18.Seed58.concrete

