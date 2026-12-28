import SeedJoint57
import SeedRate56
/-! Quantitative consequence for transitions between two composite pairs.
Both crossing families share the same time budget. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Goldbach18.Seed57
open Seed54 Seed55 Seed56 Rise56 Cross49 Finset
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q a b n d u v : ℕ}
  {x y : A k} {L : Logs k} {i j : ℤ} {c : Zone}

variable {r : ℕ}

lemma Guard.lower {R : Repeats} {m : ℕ} (g : Guard R m)
    (t : i < j) (e : R i j) : m.minFac ≤ (j-i).toNat := by
  obtain ⟨d,pr,dv,c⟩ := g
  exact (Nat.minFac_le_of_dvd pr.two_le dv).trans (Nat.le_of_dvd (by omega) (c i j e))

lemma groups (w : Walk M x y n L) (s : ℤ) (m : ℕ) (hr : 0 < r)
    (f : Zone → Zone) (inj : Function.Injective f)
    (pick : ∀ i j, s ≤ i → i < j → j < s+m → L i=L j →
      region y a b i=region y a b j → f (region y a b i)=.back ∧ r ≤ (j-i).toNat) :
    Nonempty (Keys k (m/r+4) m n) := by
  let S := Ico s (s+m)
  let C (i : ℤ) := slot (f (region y a b i)) ((i-s).toNat/r)
  have near (i : ℤ) (hi : i∈S) (j : ℤ) (hj : j∈S) (e : C i=C j)
      (e' : L i=L j) : j ≤ i := by
    by_contra! lt
    obtain ⟨li,ui⟩ := mem_Ico.mp hi
    obtain ⟨lj,uj⟩ := mem_Ico.mp hj
    obtain ⟨shape,same⟩ := slot_eq e
    obtain ⟨zone,dist⟩ := pick i j li lt uj e' (inj shape)
    have vi := Nat.div_add_mod (i-s).toNat r
    have vj := Nat.div_add_mod (j-s).toNat r
    rw [same zone] at vi
    have := Nat.mod_lt (j-s).toNat hr
    omega
  refine ⟨⟨S,L,C,?_,w.cost S,?_,?_⟩⟩
  · simp only [S,Int.card_Ico]
    omega
  · intro i hi
    obtain ⟨l,u⟩ := mem_Ico.mp hi
    have : (i-s).toNat/r ≤ m/r := Nat.div_le_div_right (by omega)
    have hlow : 0 ≤ ((m/r:ℕ) : ℤ) := Int.natCast_nonneg _
    unfold C
    cases f (region y a b i) <;> simp only [slot] <;> omega
  intro i hi j hj e eq
  exact (near j hj i hi e.symm eq.symm).antisymm (near i hi j hj e eq)

variable (h : Transfer M o z p q a b n x y L)
include h in
lemma Transfer.keyL (hr : 0 < r)
    (test : ∀ i j, Left p a b y L i j → r ≤ (j-i).toNat) :
    Nonempty (Keys k (p/r+4) p n) := by
  let f := Equiv.swap Zone.front Zone.back
  apply groups (a:=a) (b:=b) h.walk 1 _ hr f f.injective
  intro i j l t u e g
  have rep : Left p a b y L i j := ⟨by omega,t,by omega,e,g⟩
  obtain ⟨lo,hi⟩ := h.front rep
  refine ⟨?_,test i j rep⟩
  rw [region,ite_eq_right (by omega),ite_eq_left (by omega)]
  exact Equiv.swap_apply_left _ _

include h in
lemma Transfer.keyR (hr : 0 < r)
    (test : ∀ i j, Right p q a b y L i j → r ≤ (j-i).toNat) :
    Nonempty (Keys k (q/r+4) q n) := by
  apply groups (a:=a) (b:=b) h.walk (p+2) _ hr id Function.injective_id
  intro i j l t u e g
  have rep : Right p q a b y L i j := ⟨by omega,t,by omega,e,g⟩
  obtain ⟨lo,hi⟩ := h.back rep
  refine ⟨?_,test i j rep⟩
  rw [region,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
  rfl

include h in
theorem Transfer.keys (lo : a < r) (hi : r ≤ p) :
    (¬r.Prime ∧ Nonempty (Keys k (p/r.minFac+4) p n)) ∨
    Nonempty (Keys k (q/(p+q-r).minFac+4) q n) := by
  rcases h.joint lo hi with ⟨np,g⟩|g
  · exact .inl ⟨np,h.keyL (Nat.minFac_pos _) (fun _ _ e => g.lower e.2.1 e)⟩
  exact .inr (h.keyR (Nat.minFac_pos _) (fun _ _ e => g.lower e.2.1 e))

def bound (k p : ℕ) := p*Nat.log k p.minFac - (if 4 ≤ k then p else 3*p)

theorem composite (v : Valid M o z) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (ha : 1 ≤ a) (hb : 2 ≤ b) (sum : p+q=a+b) (drop : a < p) (nq : ¬ q.Prime)
    (g : run M (pair o p q) n=some (pair o a b)) :
    (¬p.Prime ∧ bound k p ≤ n) ∨ bound k q ≤ n := by
  obtain ⟨_,_,_,h⟩ := transfer v (by omega) hq ha hb sum g
  have t := h.keys drop le_rfl
  rw [show p+q-p=q by omega] at t
  rcases t with ⟨np,⟨f⟩⟩|⟨⟨f⟩⟩
  · have := f.rate o (alphabet v) (Nat.minFac_pos _) (budget_min hp np)
    exact .inl ⟨np,by unfold bound; omega⟩
  have := f.rate o (alphabet v) (Nat.minFac_pos _) (budget_min hq nq)
  exact .inr (by unfold bound; omega)

theorem both (v : Valid M o z) (hp : 2 ≤ p) (hq : 2 ≤ q) (nq : ¬ q.Prime) :
    ∃ n, 0 < n ∧ run M (pair o p q) n=some (pair o (p-1) (q+1)) ∧
      min (bound k p) (bound k q) ≤ n := by
  obtain ⟨n,pos,g⟩ := (v.updates p q hp hq).2 (fun t => nq t.2)
  refine ⟨n,pos,g,?_⟩
  rcases composite v hp hq (by omega) (by omega) (by omega) (by omega) nq g with
    ⟨_,le⟩|le <;> omega

theorem equal_squares (v : Valid M o z) (hr : r.Prime) :
    ∃ n, 0 < n ∧ run M (pair o (r^2) (r^2)) n=some (pair o (r^2-1) (r^2+1)) ∧
      r^2 * Nat.log k r ≤ n + (if 4 ≤ k then r^2 else 3*r^2) := by
  have hi := hr.two_le
  have lt : r < r^2 := by nlinarith
  have e := hr.pow_minFac (by decide : 2≠0)
  have hq : 2 ≤ r^2 := by omega
  obtain ⟨n,pos,g,price⟩ := both v hq hq (fun t => lt.ne (e.symm.trans t.minFac_eq))
  simp only [min_self,bound,e] at price
  exact ⟨n,pos,g,by omega⟩

end Goldbach18.Seed57
#print axioms Goldbach18.Seed57.Transfer.keys
#print axioms Goldbach18.Seed57.composite
#print axioms Goldbach18.Seed57.both
#print axioms Goldbach18.Seed57.equal_squares

