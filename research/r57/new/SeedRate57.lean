import SeedKeys57
import SeedSharp56
/-! Any same-total descent on seven or more states, with no compositeness
assumption, and a sharper explicit inequality at eighteen states. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Goldbach18.Seed57
open Seed54 Seed55 Seed56 Rise56 Cross49 Finset
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q a b n d u v : ℕ}
  {x y : A k} {L : Logs k} {i j : ℤ} {c : Zone}

def weighted (k p n : ℕ) : Prop :=
  (k-1)^2*(p*Nat.log k p.minFac) ≤ (k-1)^2*n + (p+4*p.minFac)*k

theorem weight (h : Keys k (p/p.minFac+4) p n) (o : Fin k) :
    weighted k p n := by
  have le := Nat.pow_log_le_self k (Nat.minFac_pos p).ne'
  have w := h.weighted o (Nat.log k p.minFac)
  have cap := Nat.mul_le_mul_right k (Nat.mul_le_mul_left (p/p.minFac+4) le)
  rw [Nat.add_mul _ _ p.minFac,Nat.div_mul_cancel (Nat.minFac_dvd p)] at cap
  rw [pow_succ k (Nat.log k p.minFac),←Nat.mul_assoc (p/p.minFac+4) _ k] at w
  unfold weighted
  omega

lemma weighted.bound_le (w : weighted k p n) (hp : 2 ≤ p) (hk : 7 ≤ k) :
    bound k p ≤ n := by
  have h : 5*k ≤ (k-1)^2 := by
    obtain ⟨l,e⟩ := Nat.exists_eq_add_of_le hk
    rw [e,show 7+l-1=6+l by omega]
    nlinarith
  have low := Nat.le_of_dvd (by omega : 0 < p) (Nat.minFac_dvd p)
  have e := Nat.mul_le_mul_right k (show p+4*p.minFac ≤ 5*p by omega)
  rw [mul_right_comm 5] at e
  have e' := Nat.mul_le_mul_right p h
  have pos : 0 < (k-1)^2 := by omega
  have price : p*Nat.log k p.minFac ≤ n+p := by
    apply Nat.le_of_mul_le_mul_left _ pos
    rw [Nat.mul_add]
    unfold weighted at w
    omega
  unfold bound
  rw [ite_eq_left (by omega)]
  omega

theorem descent (v : Valid M o z) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (ha : 1 ≤ a) (hb : 2 ≤ b) (sum : p+q=a+b) (drop : a < p)
    (g : run M (pair o p q) n=some (pair o a b)) :
    (¬p.Prime ∧ weighted k p n) ∨ weighted k q n := by
  obtain ⟨_,_,_,h⟩ := transfer v (by omega) hq ha hb sum g
  have t := h.keys drop le_rfl
  rw [show p+q-p=q by omega] at t
  rcases t with ⟨np,⟨f⟩⟩|⟨⟨f⟩⟩
  · exact .inl ⟨np,weight f o⟩
  exact .inr (weight f o)

theorem down_rate (v : Valid M o z) (hk : 7 ≤ k) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (ha : 1 ≤ a) (hb : 2 ≤ b) (sum : p+q=a+b) (drop : a < p)
    (g : run M (pair o p q) n=some (pair o a b)) :
    (¬p.Prime ∧ bound k p ≤ n) ∨ bound k q ≤ n := by
  rcases descent v hp hq ha hb sum drop g with ⟨np,l⟩|r
  · exact .inl ⟨np,l.bound_le hp hk⟩
  exact .inr (r.bound_le hq hk)

theorem eighteen {M : Machine 18} {o z : Fin 18}
    (v : Valid M o z) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (ha : 1 ≤ a) (hb : 2 ≤ b) (sum : p+q=a+b) (drop : a < p)
    (g : run M (pair o p q) n=some (pair o a b)) :
    (¬p.Prime ∧ 289*(p*Nat.log 18 p.minFac) ≤ 289*n+18*(p+4*p.minFac)) ∨
    289*(q*Nat.log 18 q.minFac) ≤ 289*n+18*(q+4*q.minFac) := by
  rw [Nat.mul_comm 18 (p+_),Nat.mul_comm 18 (q+_)]
  exact descent v hp hq ha hb sum drop g

end Goldbach18.Seed57
#print axioms Goldbach18.Seed57.descent
#print axioms Goldbach18.Seed57.down_rate
#print axioms Goldbach18.Seed57.eighteen

