import SeedWalk57
import SeedPrime57
/-! At every skipped index, *all* repeats on at least one side have a
single common prime divisor of their distances dividing that coordinate.
A prime left coordinate forces the assertion on the right. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Goldbach18.Seed57
open Seed54 Seed55 Seed56 Rise56 Cross49 Finset
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q a b n d u v : ℕ}
  {x y : A k} {L : Logs k} {i j : ℤ} {c : Zone}

variable (h : Transfer M o z p q a b n x y L) {r : ℕ}

include h in
theorem Transfer.force (lo : a < r) (hi : r ≤ p)
    (pump : ∃ u, Combo (Left p a b y L) u ∧ (r+u).Prime) :
    Guard (Right p q a b y L) (p+q-r) := by
  obtain ⟨u,comb,pr⟩ := pump
  have := h.hq
  have := h.hb
  have := h.sum
  have := h.ha
  by_contra no
  obtain ⟨v,d,m,l,pos,cp⟩ := coprime_combo no (by omega) (fun _ _ e => e.2.1)
  have family : Family M o (p+u) (q+v) (a+u) (b+v) d := by
    intro j
    rw [Nat.add_assoc,Nat.add_assoc]
    exact h.extend comb (m.add (l.mul j))
  apply family.common h.valid (by omega) (by omega) (by omega) (by omega)
    (by omega) pos (by omega) (by omega) pr
  rwa [show p+u+(q+v)-(r+u)=p+q-r+v by omega]

include h in
theorem Transfer.prime (lo : a < r) (hi : r ≤ p) (pr : r.Prime) :
    Guard (Right p q a b y L) (p+q-r) :=
  h.force lo hi ⟨0,.zero,pr⟩

include h in
theorem Transfer.joint (lo : a < r) (hi : r ≤ p) :
    (¬ r.Prime ∧ Guard (Left p a b y L) r) ∨
    Guard (Right p q a b y L) (p+q-r) := by
  by_cases pr : r.Prime
  · exact .inr (h.prime lo hi pr)
  by_cases test : Guard (Left p a b y L) r
  · exact .inl ⟨pr,test⟩
  have := h.ha
  exact .inr (h.force lo hi (pump_prime test (by omega) (fun _ _ e => e.2.1)))

theorem transfer (v : Valid M o z) (hp : 1 ≤ p) (hq : 2 ≤ q)
    (ha : 1 ≤ a) (hb : 2 ≤ b) (sum : p+q=a+b)
    (g : run M (pair o p q) n=some (pair o a b)) :
    ∃ x y L, Transfer M o z p q a b n x y L := by
  let x : A k := ⟨o,0,(pair o p q).2⟩
  have inp : Seed55.view x=pair o p q := by simp [x,Seed55.view,pair]
  rw [←inp] at g
  obtain ⟨y,L,w,u⟩ := realize g
  exact ⟨x,y,L,v,hp,hq,ha,hb,sum,w,rfl,inp,u⟩

end Goldbach18.Seed57
#print axioms Goldbach18.Seed57.Transfer.joint
#print axioms Goldbach18.Seed57.Transfer.prime

