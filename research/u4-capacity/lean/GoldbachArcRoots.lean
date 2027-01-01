import GoldbachOrbitCriterion

/-!
# The two excluded residue classes after a dyadic dilation
-/

namespace ArcRoots
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open FreeTarget PrimeFamilies EulerBounds ClassParameters
open MarkedUniform (levelZ)

def root (m r p : ℕ) := (-(r:ZMod p) * (m:ZMod p)⁻¹).val
def shift (a : ℤ) (p : ℕ) := (-(a:ZMod p)).val

def rules (m r : ℕ) (a : ℤ) : Rule :=
  ⟨fun p => if p = 2 then shift a p else root m r p,shift a,by simp [Nat.ModEq]⟩

theorem unit {m p : ℕ} (hm : ∃ j : ℕ, m = 2^j) (hp : p.Prime) (hn : p ≠ 2) :
    m.Coprime p := by
  obtain ⟨j,rfl⟩ := hm
  exact ((Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hn)).pow_left j

theorem root_eq {m p : ℕ} [NeZero p] (hu : m.Coprime p) (r : ℕ) :
    (m:ZMod p) * (root m r p:ZMod p) = -(r:ZMod p) := by
  rw [root,ZMod.natCast_zmod_val,mul_left_comm,ZMod.coe_mul_inv_eq_one _ hu,mul_one]

theorem collision {m p r : ℕ} {a b : ℤ} (hm : ∃ j : ℕ, m = 2^j)
    (hb : (r:ℤ)-m*a = b) (hp : p.Prime)
    (h : (rules m r a).u p ≡ (rules m r a).v p [MOD p]) :
    p ∣ 2*b.natAbs := by
  by_cases hn : p = 2
  · exact dvd_mul_of_dvd_left (dvd_of_eq hn) _
  have : NeZero p := ⟨hp.ne_zero⟩
  have he := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  simp only [rules,hn,ite_false] at he
  have hh := root_eq (unit hm hp hn) r
  rw [he,shift,ZMod.natCast_zmod_val,mul_neg,neg_inj] at hh
  have hd : (p:ℤ) ∣ b := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    rw [← hb]
    push_cast
    rw [hh,sub_self]
  exact dvd_mul_of_dvd_right (by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd) _

theorem cost {m r t : ℕ} {a b : ℤ} (hm : ∃ j : ℕ, m = 2^j)
    (hb : (r:ℤ)-m*a = b) (ht : 1 ≤ t) (he : b.natAbs = t) (N : ℕ) :
    (rules m r a).cost N ≤ 2 * P t := by
  refine le_trans (b:=P (2*t)) ?_ ?_
  · apply ClassParameters.mono (good.factors _)
    intro p hp
    obtain ⟨hp,hh⟩ := mem_filter.mp hp
    have hq := (Nat.mem_primesLE.mp hp).2
    have hd := collision hm hb hq hh
    rw [he] at hd
    exact Nat.mem_primeFactors.mpr ⟨hq,hd,by omega⟩
  · have h := OrbitEuler.cost (m:=2) (j:=t) (by decide) ht
    rw [show Nat.totient 2 = 1 by decide,Nat.cast_one,one_mul,mul_comm t 2] at h
    push_cast at h
    exact h

def rough (N n : ℕ) := ∀ p ∈ (levelZ N).primesLE, ¬p ∣ n

def orient (d : Bool) (x : ℕ) : ℤ := if d then -(x:ℤ) else x

theorem pass {N x y i m r : ℕ} {d : Bool} {a : ℤ} (hm : ∃ j : ℕ, m = 2^j)
    (hx : rough N x) (hy : rough N y) (h₁ : orient d x = i+a) (h₂ : y = r + m*i) :
    (rules m r a).survives (levelZ N) i := by
  intro p hp
  have hq := (Nat.mem_primesLE.mp hp).2
  have : NeZero p := ⟨hq.ne_zero⟩
  have hv : ¬i ≡ shift a p [MOD p] := by
    intro hi
    have hi' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hi
    rw [shift,ZMod.natCast_zmod_val] at hi'
    have hx' := congrArg (fun z : ℤ => (z:ZMod p)) h₁
    rw [Int.cast_add,Int.cast_natCast,hi',neg_add_cancel] at hx'
    apply hx p hp
    rw [← ZMod.natCast_eq_zero_iff]
    cases d <;> simpa [orient] using hx'
  refine ⟨?_,hv⟩
  by_cases he : p=2
  · simpa [rules,he] using hv
  simp only [rules,he,ite_false]
  intro hi
  have hi' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hi
  apply hy p hp
  rw [← ZMod.natCast_eq_zero_iff,h₂,Nat.cast_add,Nat.cast_mul,hi',
    root_eq (unit hm hq he),add_neg_cancel]

end
end ArcRoots
