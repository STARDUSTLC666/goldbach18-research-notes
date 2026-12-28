import SeedJunction60
import SeedEscape60
/-! The time phase of a ray/stream intersection is single-valued
and grows at least quadratically across consecutive parameters. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9000
namespace Goldbach18.Seed62
open Twin33 Seed54 Cross49 Rise56 Seed59 Unit50 Seed60
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q a b n t u : ℕ}
  {x y : Config k} {i j : ℤ}

def Lock (M : Machine k) (o : Fin k) (p : ℕ) (i : ℤ) :=
  ∃ n t y, run M (ray o) n=some y ∧ run M (stream o p) t=some y ∧ (t:ℤ)-n=i

def Joins (M : Machine k) (o : Fin k) (p : ℕ) := 1 ≤ p ∧ ∃ i, Lock M o p i

theorem Lock.sync (v : Valid M o z) (P : Lock M o p i) (Q : Lock M o q j) :
    ∃ d r s w, run M (ray o) d=some w ∧ run M (stream o p) r=some w ∧
      run M (stream o q) s=some w ∧ (r:ℤ)-d=i ∧ (s:ℤ)-d=j := by
  obtain ⟨n,t,x,e,f,a⟩ := P
  obtain ⟨m,u,y,g,h,b⟩ := Q
  obtain ⟨w,z⟩ := ray_total v (n+m)
  refine ⟨n+m,t+m,u+n,w,z,?_,?_,by omega,by omega⟩
  · rw [run_add,e] at z
    rwa [run_add,f]
  rw [Nat.add_comm,run_add,g] at z
  rwa [run_add,h]

theorem Lock.order (v : Valid M o z) (P : Lock M o p i) (Q : Lock M o q j)
    (hq : 1 ≤ q) (lt : q ≤ p) :
    (∀ r, q < r → r ≤ p → ¬r.Prime) ∧
      ∃ n, run M (stream o p) n=some (stream o q) ∧
        (n:ℤ)=i-j ∧ (p-q)*(p+q+3) ≤ n := by
  obtain ⟨d,r,s,w,_,a,b,y,z⟩ := P.sync v Q
  obtain ⟨np,_,_⟩ := through v hq lt le_rfl a b
  obtain ⟨low,hit⟩ := aligned v hq lt a b
  exact ⟨np,r-s,hit,by omega,by omega⟩

theorem rigid (v : Valid M o z) (P : Lock M o p i) (Q : Lock M o q j)
    (hp : 1 ≤ p) (hq : 1 ≤ q) : (p=q ↔ i=j) ∧ (p<q ↔ i<j) := by
  have le : ∀ {a b : ℕ} {x y : ℤ}, Lock M o a x → Lock M o b y →
      1 ≤ a → a ≤ b → x ≤ y ∧ (x=y → a=b) := by
    intro a b x y u w l r
    obtain ⟨_,m,_,eq,h⟩ := w.order v u l r
    have := Nat.le_mul_of_pos_right (b-a) (show 0<b+a+3 by omega)
    omega
  by_cases u : p=q
  · subst q
    have := le P Q hp le_rfl
    have := le Q P hq le_rfl
    omega
  rcases lt_or_gt_of_ne u with f|f
  · have := le P Q hp f.le
    omega
  have := le Q P hq f.le
  omega

theorem unique (v : Valid M o z) (P : Lock M o p i) (Q : Lock M o q i)
    (hp : 1 ≤ p) (hq : 1 ≤ q) : p=q :=
  (rigid v P Q hp hq).1.mpr rfl

end Goldbach18.Seed62
#print axioms Goldbach18.Seed62.Lock.sync
#print axioms Goldbach18.Seed62.Lock.order
#print axioms Goldbach18.Seed62.rigid
#print axioms Goldbach18.Seed62.unique
