import SeedRow57
/-! A short balanced descent must sit inside a whole rectangle of actual
descents with bounded periods. Every shifted interval is trigger-free. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Goldbach18.Seed57
open Seed54 Seed55 Seed56 Rise56 Cross49 Finset
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q a b n d u v : ℕ}
  {x y : A k} {L : Logs k} {i j : ℤ} {c : Zone}

variable {A m r : ℕ} {R : Repeats} {s t : ℤ}

def cap (k A : ℕ) := k^(4*A+4)

lemma impossible_keys (v : Valid M o z) (big : 4*cap k A ≤ m) (time : n ≤ A*(4*m))
    (keys : Nonempty (Keys k (m/cap k A+4) m n)) : False := by
  obtain ⟨w⟩ := keys
  have hk := alphabet v
  have hr : 0 < cap k A := Nat.pow_pos (by omega)
  have budget : (m/cap k A+4)*cap k A ≤ 2*m := by
    rw [Nat.add_mul]
    have := Nat.div_mul_le_self m (cap k A)
    omega
  have raw := w.rate o hk hr (fun _ => budget)
  have le : 4*A+4 ≤ Nat.log k (cap k A) := Nat.le_log_of_pow_le hk le_rfl
  have c := (Nat.mul_le_mul_left m le).trans raw
  rw [show m*(4*A+4)=A*(4*m)+4*m by ring] at c
  split at c <;> omega

lemma Guard.exclude (g : Guard R r) (hr : 2 ≤ r) (bad : ¬r.Prime)
    (rep : R i j) (u : ℕ) : ¬(r+(j-i).toNat*u).Prime := by
  obtain ⟨d,pr,dv,all⟩ := g
  have le := Nat.le_of_dvd (by omega : 0 < r) dv
  have ne : d ≠ r := by rintro rfl; exact bad pr
  have f := pr.two_le
  intro hit
  have h := dvd_add dv (dvd_mul_of_dvd_left (all i j rep) u)
  rcases (Nat.dvd_prime hit).mp h with e|e <;> omega

variable (h : Transfer M o z p q a b n x y L)
include h in
lemma Transfer.tile (l : Left p a b y L i j) (r : Right p q a b y L s t)
    (small : (t-s).toNat < q) (u v : ℕ) :
    Clear (p+(j-i).toNat*u) (q+(t-s).toNat*v) (a+(j-i).toNat*u) := by
  intro w lo hi test
  let m := w-(j-i).toNat*u
  have hm : a < m := by unfold m;omega
  have mp : m ≤ p := by unfold m;omega
  have ha := h.ha
  rcases h.joint hm mp with ⟨np,g⟩|g
  · apply g.exclude (by omega) np l u
    rw [show m+(j-i).toNat*u=w by unfold m;omega]
    exact test.1
  have low : p+q-m ≥ 2 := by have := h.hq;omega
  have bad : ¬(p+q-m).Prime := by
    intro pr
    have far := g.lower r.2.1 r
    rw [pr.minFac_eq] at far
    omega
  apply g.exclude low bad r v
  rw [show p+q-m+(t-s).toNat*v=p+(j-i).toNat*u+(q+(t-s).toNat*v)-w by unfold m;omega]
  exact test.2

def Rectangle (M : Machine k) (o : Fin k) (p q a b d e : ℕ) :=
  ∀ u v : ℕ, Clear (p+d*u) (q+e*v) (a+d*u) ∧
    ∃ t, run M (pair o (p+d*u) (q+e*v)) t=some (pair o (a+d*u) (b+e*v))

theorem rectangle (v : Valid M o z) (hp : 1 ≤ p) (hq : 2 ≤ q)
    (ha : 1 ≤ a) (hb : 2 ≤ b) (sum : p+q=a+b)
    (g : run M (pair o p q) n=some (pair o a b))
    (big : 4*cap k A ≤ min p q) (time : n ≤ A*(4*min p q)) :
    ∃ d e, 0 < d ∧ d < cap k A ∧ 0 < e ∧ e < cap k A ∧ Rectangle M o p q a b d e := by
  obtain ⟨x,y,L,h⟩ := transfer v hp hq ha hb sum g
  have hk := alphabet v
  have hr : 0 < cap k A := Nat.pow_pos (by omega)
  have ml := time.trans (Nat.mul_le_mul_left A (Nat.mul_le_mul_left 4 (min_le_left p q)))
  have mr := time.trans (Nat.mul_le_mul_left A (Nat.mul_le_mul_left 4 (min_le_right p q)))
  have left : ∃ i j, Left p a b y L i j ∧ (j-i).toNat < cap k A := by
    by_contra! low
    exact impossible_keys v (by omega) ml (h.keyL hr low)
  have right : ∃ s t, Right p q a b y L s t ∧ (t-s).toNat < cap k A := by
    by_contra! low
    exact impossible_keys v (by omega) mr (h.keyR hr low)
  obtain ⟨i,j,l,u⟩ := left
  obtain ⟨s,t,r,w⟩ := right
  have ll := l.2.1
  have rr := r.2.1
  refine ⟨(j-i).toNat,(t-s).toNat,by omega,u,by omega,w,?_⟩
  intro c d
  exact ⟨h.tile l r (by omega) c d,
    h.extend ((Combo.single l).mul c) ((Combo.single r).mul d)⟩

end Goldbach18.Seed57
#print axioms Goldbach18.Seed57.Transfer.tile
#print axioms Goldbach18.Seed57.rectangle

