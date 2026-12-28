import Probe65
import Mathlib.NumberTheory.PrimesCongruentOne
/-! The two independent decisions are uniquely determined by Valid.
A factorial isolates the current pair even when the direct update may
be preceded by arbitrarily many other pair visits. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Goldbach18.Split65
open Cross49 Seed54
variable {k p q d : ℕ} {M : Machine k} {o z : Fin k}
    {L R D : ℕ → Prop}

/-- With q sufficiently large and congruent to 1 modulo p!,
each q+j for 1 ≤ j ≤ p−2 has the proper divisor j+1. -/
theorem isolated (hp : 2≤p) (h : p < q) (e : q ≡ 1 [MOD p.factorial]) :
    Quiet (p-1) (q+1) := by
  intro i hi w bad
  have := w.two_le
  have a : p-i+1 ∣ p.factorial := Nat.dvd_factorial (by omega) (by omega)
  have b : p.factorial ∣ q-1 := (Nat.modEq_iff_dvd' (by omega : 1≤q)).mp e.symm
  have c : p-i+1 ∣ p-1+(q+1)-i := by
    rw [show p-1+(q+1)-i = (p-i+1)+(q-1) by omega]
    exact dvd_add (dvd_refl _) (a.trans b)
  rcases (Nat.dvd_prime bad).mp c with x|x <;> omega

theorem sample (hp : 2≤p) (n : ℕ) :
    ∃ q, n < q ∧ q.Prime ∧ Quiet (p-1) (q+1) := by
  obtain ⟨q,t,l,h⟩ := Nat.exists_prime_gt_modEq_one (n+p) (Nat.factorial_pos p).ne'
  exact ⟨q,by omega,t,isolated hp (by omega) h⟩

def Separate (M : Machine k) (o : Fin k) (L R : ℕ → Prop) :=
  ∀ p q, 2≤p → 2≤q → Gate M o p q (L p ∧ R q)

def Exact (D : ℕ → Prop) := ∀ n, 2≤n → (D n ↔ n.Prime)

theorem right (v : Valid M o z) (g : Separate M o L R) : Exact R := by
  have h (q : ℕ) (u : 2≤q) : (L 2 ∧ R q) ↔ q.Prime :=
    atTwo (fromValid v) u (g 2 q le_rfl u) (v.updates 2 q le_rfl u)
  have l := ((h 2 le_rfl).mpr Nat.prime_two).1
  intro q u
  exact (and_iff_right l).symm.trans (h q u)

theorem left (v : Valid M o z) (g : Separate M o L R) : Exact L := by
  intro p hp
  obtain ⟨q,_,prime,h⟩ := sample hp 0
  have r := (right v g _ prime.two_le).mpr prime
  have e := forced v hp prime.two_le h (g p q hp prime.two_le)
  exact (and_iff_left r).symm.trans (e.trans (and_iff_left prime))

theorem uniqueSplit (v : Flow M o z) (g : Separate M o L R) :
    Valid M o z ↔ (Exact L ∧ Exact R) := by
  constructor
  · intro h
    exact ⟨left h g,right h g⟩
  rintro ⟨l,r⟩
  refine ⟨?_,v.units,v.stops⟩
  intro p q hp hq
  have h := g p q hp hq
  rw [l _ hp,r _ hq] at h
  exact h

/-- No independence between the two inputs is required. On each fixed
prime left input, any decision that always realizes its chosen action must
distinguish arbitrarily large q and q² in the same residue class. -/
theorem square (v : Valid M o z) (hp : p.Prime)
    (g : ∀ q, 2≤q → Gate M o p q (D q)) (n : ℕ) (hd : 0 < d) :
    ∃ q, n < q ∧ q.Prime ∧ q ≡ q*q [MOD d] ∧ D q ∧ ¬D (q*q) := by
  obtain ⟨q,u,l,e⟩ := Nat.exists_prime_gt_modEq_one (n+p)
    (Nat.mul_pos (Nat.factorial_pos p) hd).ne'
  have a := hp.two_le
  have b := u.two_le
  have lt : q < q*q := by
    simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1 < q) u.pos
  have f : q ≡ 1 [MOD p.factorial] := e.of_dvd (dvd_mul_right _ _)
  have r : q ≡ 1 [MOD d] := e.of_dvd (dvd_mul_left _ _)
  have s : q*q ≡ 1 [MOD p.factorial] := by simpa using f.mul f
  have t : q ≡ q*q [MOD d] := by simpa using (r.mul_left q).symm
  have p₁ := forced v a b (isolated a (by omega) f) (g q b)
  have p₂ := forced v a (by omega : 2≤q*q) (isolated a (by omega) s)
    (g (q*q) (by omega))
  refine ⟨q,by omega,u,t,p₁.mpr ⟨hp,u⟩,?_⟩
  intro yes
  have bad := (p₂.mp yes).2
  rcases (Nat.dvd_prime bad).mp (dvd_mul_right q q) with e|e <;> omega

theorem noResidues (v : Valid M o z) (hp : p.Prime)
    (g : ∀ q, 2≤q → Gate M o p q (D q)) (n : ℕ) (hd : 0 < d) :
    ¬ ∀ a b : ℕ, n≤a → n≤b → a ≡ b [MOD d] → (D a ↔ D b) := by
  intro h
  obtain ⟨q,l,u,t,a,b⟩ := square v hp g n hd
  have lt : q < q*q := by
    simpa using Nat.mul_lt_mul_of_pos_left (by have := u.two_le;omega : 1 < q) u.pos
  exact b ((h _ _ (by omega) (by omega) t).mp a)

end Goldbach18.Split65
#print axioms Goldbach18.Split65.isolated
#print axioms Goldbach18.Split65.sample
#print axioms Goldbach18.Split65.right
#print axioms Goldbach18.Split65.left
#print axioms Goldbach18.Split65.uniqueSplit
#print axioms Goldbach18.Split65.square
#print axioms Goldbach18.Split65.noResidues
