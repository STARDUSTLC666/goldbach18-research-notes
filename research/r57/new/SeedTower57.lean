import SeedProduct57
import SeedShift57
/-! Realize the product and the time inequalities on the same nonempty
family of entirely composite tests. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Goldbach18.Seed57
open Seed54 Seed55 Seed56 Rise56 Cross49 Finset
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q a b n d u v : ℕ}
  {x y : A k} {L : Logs k} {i j : ℤ} {c : Zone}

variable {X Y T C : ℕ}

theorem offset_product (k X Y C : ℕ) (size : k^(4*C+10) ≤ X) :
    k^((4*C+10)*(primes X Y).card) ≤ primeProduct X Y := by
  rw [pow_mul]
  calc
    _ = ∏ _r ∈ primes X Y, k^(4*C+10) := by simp
    _ ≤ _ := by
      unfold primeProduct
      apply Finset.prod_le_prod
      intro r hr
      exact size.trans (mem_Ioc.mp (mem_filter.mp hr).1).1.le

def Separated (k T X Y C : ℕ) (y : A k) (L : Logs k) :=
  ∀ i j s t, Left (T+Y) (T+X) (T-X) y L i j →
    Right (T+Y) (T-Y) (T+X) (T-X) y L s t →
    k^((4*C+10)*(primes X Y).card) ≤ (j-i).toNat*(t-s).toNat

theorem joint_cost (v : Valid M o z) (hk : 7 ≤ k) (C J B : ℕ) :
    ∃ X Y T n, 1 ≤ X ∧ X < Y ∧ 2*Y < T ∧ B < T ∧ J ≤ (primes X Y).card ∧
      AllComposite T X Y ∧
      run M (pair o (T+Y) (T-Y)) n=some (pair o (T+X) (T-X)) ∧
      charge (T+Y) (T-Y) + (primes X Y).card*(C*(2*T)) ≤ charge (T+X) (T-X) + n ∧
      (∀ x y L, Transfer M o z (T+Y) (T-Y) (T+X) (T-X) n x y L →
        Separated k T X Y C y L) := by
  let X := k^(4*C+10)
  have lx : 1 ≤ X := Nat.pow_pos (by omega)
  obtain ⟨Y,xy,count⟩ := many X (J+1)
  have strict : X < Y := by
    by_contra! e
    rw [show Y=X by omega] at count
    simp [primes] at count
  let P := primeProduct X Y
  let T := (2*Y+B+P+1).factorial
  have pos : 2*Y+B+P+1 ≤ T := Nat.self_le_factorial _
  have cov : covers Y T := fun _ h pr => Nat.dvd_factorial pr.pos (by omega)
  have full : covers P T := fun _ h pr => Nat.dvd_factorial pr.pos (by omega)
  obtain ⟨c,n,g,price⟩ := shifted (C:=C) v hk lx xy (by omega : 2*Y < T) cov le_rfl
  refine ⟨X,Y,T,n,lx,strict,by omega,by omega,by omega,c,g,price,?_⟩
  intro x y L h i j s t l r
  exact (offset_product k X Y C le_rfl).trans (h.product (by omega) full l r)

end Goldbach18.Seed57
#print axioms Goldbach18.Seed57.offset_product
#print axioms Goldbach18.Seed57.joint_cost

