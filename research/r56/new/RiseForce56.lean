import RisePump56
import FlowBridge56
/-! Force an arbitrarily long initial descent by a factorial extension.
Here the cost of that descent contradicts the linear cost of splicing. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Goldbach18.Rise56
open Seed54 Seed56 Cross49
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q r s n d w : ℕ} {c : Zone}

theorem pad (a N : ℕ) (ha : 2≤a) (le : a≤N) : ¬(a+N.factorial).Prime := by
  intro u
  have h : a ∣ a+N.factorial := dvd_add (dvd_refl _) (Nat.dvd_factorial (by omega) le)
  have := Nat.factorial_pos N
  rcases (Nat.dvd_prime u).mp h with e|e <;> omega

theorem price (v : Valid M o z) (hp : 2≤p) (hq : 2≤q)
    (hr : 1≤r) (hs : 2≤ s) (eq : r+s=p+q+2*(w+1))
    (hd : 0<d) (inward : c=.front ∨ c=.back) (h : Cheap M o p q r s n d c) :
    False := by
  let b := d*(n+1)
  let N := p+q+r+s+d+4*n+b+3
  have lo : n+1≤b := Nat.le_mul_of_pos_left _ hd
  have large : N≤N.factorial := Nat.self_le_factorial _
  obtain ⟨j,e⟩ := Nat.dvd_factorial hd (show d≤N by unfold N;omega)
  obtain ⟨t,g,up⟩ := h (n+1+j)
  rw [show d*(n+1+j)=b+N.factorial by rw [Nat.mul_add,e]] at g up
  let x := b+N.factorial
  let R := r+front c x
  let S := s+back c x
  have bounds : 1≤R ∧ 2≤S := ⟨hr.trans (Nat.le_add_right _ _),hs.trans (Nat.le_add_right _ _)⟩
  have sum : R+S=p+x+q+2*(w+1) := by
    rcases inward with rfl|rfl <;> simp only [R,S,front,back,reduceCtorEq,↓reduceIte] <;> omega
  have start : ∀ i, i<n → ¬((p+x-i).Prime ∧ (q+i).Prime) := by
    intro i hi test
    have u := test.1
    rw [show p+x-i=p+b-i+N.factorial by unfold x;omega] at u
    exact pad _ _ (by omega) (by unfold N;omega) u
  have endtest : (∀ i, 2 ≤ i → i < S → ¬(R+S-i).Prime) ∨ Quiet R S := by
    rcases inward with rfl|rfl
    · left
      intro i _ hi
      simp only [R,S,front,back,reduceCtorEq,↓reduceIte,Nat.add_zero] at hi ⊢
      rw [show r+x+s-i=r+b+s-i+N.factorial by unfold x;omega]
      exact pad _ _ (by omega) (by unfold N;omega)
    right
    simp only [R,S,front,back,reduceCtorEq,↓reduceIte,Nat.add_zero,x,←Nat.add_assoc]
    exact silence (by omega) (by unfold N;omega)
  have lower : 2*n+x+1 ≤ 2*(p+x-n)+2 := by
    have : 4*n≤N := by unfold N;omega
    unfold x
    omega
  have u := bridge_strict v (show n+1≤p+x by unfold x;omega) hq
    bounds.1 bounds.2 sum start endtest lower g
  exact (Nat.not_lt_of_ge up) u

end Goldbach18.Rise56
#print axioms Goldbach18.Rise56.pad
#print axioms Goldbach18.Rise56.price
