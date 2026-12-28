import Blocks70
/-! Right summands are tried in increasing order. The hypothesis is
one-sided. An acceptance on the left can be repeated after d more cells.
Nothing is assumed about the right-hand computation or small inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace TM17.Uniform
open Finset

def RepeatLeft (P : ℕ → ℕ → Prop) (c d : ℕ) : Prop :=
  ∀ p q, c ≤ p → 2 ≤ q → P p q → P (p+d) q

def First (P : ℕ → ℕ → Prop) (n p q : ℕ) : Prop :=
  2≤p ∧ 2≤q ∧ p+q=2*n+4 ∧ P p q ∧
  ∀ a b, 2≤a → 2≤b → a+b=2*n+4 → b<q → ¬P a b

def Genuine (P : ℕ → ℕ → Prop) (n : ℕ) : Prop :=
  ∃ p q, First P n p q ∧ p.Prime ∧ q.Prime

variable {P : ℕ → ℕ → Prop} {c d : ℕ}

lemma RepeatLeft.many (h : RepeatLeft P c d) {p q : ℕ} (le : c≤p) (hq : 2≤q)
    (ok : P p q) (k : ℕ) : P (p+d*k) q := by
  induction k with
  | zero => simpa using ok
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact h _ q (by omega) hq ih

/-- In each residue class containing a yes with left term at least c,
fix one such total. At every later total in this class its right term
still works. Earlier totals in this class are already bounded. -/
theorem endpoint (hd : 0<d) (h : RepeatLeft P c d) :
    ∃ B, ∀ n p q, First P n p q → min p q ≤ B := by
  classical
  let ok := fun r s : ℕ => s%d=r ∧ ∃ a b, 2≤a ∧ c≤a ∧ 2≤b ∧ a+b=s ∧ P a b
  let f := fun r => if e : ∃ s, ok r s then Nat.find e else 0
  refine ⟨c + ∑ r ∈ range d, f r,?_⟩
  rintro n p q ⟨hp,hq,eq,pass,first⟩
  by_cases u : c≤p
  · let r := (p+q)%d
    have good : ∃ s, ok r s := ⟨p+q,rfl,p,q,hp,u,hq,rfl,pass⟩
    have le : f r ≤ p+q := by
      simp only [f,dite_eq_left good]
      exact Nat.find_min' good ⟨rfl,p,q,hp,u,hq,rfl,pass⟩
    have witness : ok r (f r) := by
      simp only [f,dite_eq_left good]
      exact Nat.find_spec good
    obtain ⟨he,a,b,ha,hc,hb,ab,accept⟩ := witness
    let k := (p+q)/d - f r/d
    have total : a+d*k+b = 2*n+4 := by
      have ord : f r/d ≤ (p+q)/d := Nat.div_le_div_right le
      have e₁ := Nat.mod_add_div (p+q) d
      have e₂ := Nat.mod_add_div (f r) d
      change f r % d = (p+q)%d at he
      unfold k
      rw [Nat.mul_sub]
      omega
    have upper : f r ≤ ∑ i ∈ range d, f i :=
      single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.mod_lt _ hd))
    have bound : q≤b := le_of_not_gt fun gt =>
      first (a+d*k) b (by omega) hb total gt (h.many hc hb accept k)
    omega
  omega

theorem obstruction (hd : 0<d) (h : RepeatLeft P c d) :
    Sparse (Genuine P) ∧ ∃ B, ∀ L t j, j<L → ¬Genuine P (offset B L t+j) := by
  obtain ⟨B,hB⟩ := endpoint hd h
  have imp : ∀ n, Genuine P n → Small B n := by
    rintro n ⟨p,q,f,hp,hq⟩
    exact ⟨p,q,f.2.2.1,hp,hq,hB n p q f⟩
  exact ⟨(boundedSparse B).mono imp,B,fun L t j hj g => gap B L t j hj (imp _ g)⟩

end TM17.Uniform
#print axioms TM17.Uniform.endpoint
#print axioms TM17.Uniform.obstruction
