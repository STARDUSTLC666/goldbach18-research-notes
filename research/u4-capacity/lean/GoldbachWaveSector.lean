import GoldbachWaveBoundary

/-!
# Fourier coefficients of a rotated disk with arbitrary real character weights
-/

namespace WaveSector
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open ZMod WaveFourier OrbitOdd ArcDisk

variable {q n : ℕ} [NeZero q] [NeZero n]

def slice (q : ℕ) [NeZero q] (w : DirichletCharacter ℂ q → ℝ) (z : ℂ) (δ : ℝ) :=
  ∑ χ ∈ disk q z δ, w χ

def turn (u z : ℂ) (δ : ℝ) (t : ZMod n) : ℂ :=
  if ‖u-z*stdAddChar t‖ ≤ δ then 1 else 0

def signal (q : ℕ) [NeZero q] (w : DirichletCharacter ℂ q → ℝ)
    (z : ℂ) (δ : ℝ) (t : ZMod n) : ℂ := slice q w (z*stdAddChar t) δ

def moment (q : ℕ) [NeZero q] (w : DirichletCharacter ℂ q → ℝ) (j : ℕ) :=
  ∑ χ ∈ oddSet q, χ (2:ZMod q)^j * (w χ:ℂ)

theorem expand (w : DirichletCharacter ℂ q → ℝ) (z : ℂ) (δ : ℝ) (t : ZMod n) :
    signal q w z δ t =
    ∑ χ ∈ oddSet q, turn (χ (2:ZMod q)) z δ t * (w χ:ℂ) := by
  simp [signal,slice,disk,sum_filter,turn,ite_mul,apply_ite Complex.ofReal]

theorem label (ho : Odd q) (χ : DirichletCharacter ℂ q) :
    ∃ i : ZMod q.totient, stdAddChar i = χ (2:ZMod q) := by
  have h : IsUnit (2:ZMod q) := by
    simpa using (isUnit_iff_coprime 2 q).mpr (Nat.coprime_two_left.mpr ho)
  have hp : χ (2:ZMod q)^q.totient = 1 := by
    rw [← map_pow,← h.unit_spec,← Units.val_pow_eq_pow_val,ZMod.pow_totient,
      Units.val_one,map_one]
  have he := Complex.isPrimitiveRoot_exp q.totient (NeZero.ne _)
  have hu : IsPrimitiveRoot (stdAddChar (1:ZMod q.totient)) q.totient := by
    have hw := toCircle_natCast (N:=q.totient) 1
    rw [Nat.cast_one,Nat.cast_one,mul_one] at hw
    rw [stdAddChar_apply,hw]
    exact he
  obtain ⟨i,_,hi⟩ := hu.eq_pow_of_pow_eq_one hp
  refine ⟨i,?_⟩
  rw [← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,mul_one] at hi
  exact hi

theorem displacement (z : ℂ) (δ : ℝ) (i k : ZMod n) :
    ft (turn (stdAddChar i) z δ) k = (stdAddChar i)^k.val * ft (turn 1 z δ) k := by
  rw [← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,natCast_zmod_val,mul_comm k,ft,ft,mul_sum]
  refine Fintype.sum_equiv (Equiv.subRight i) _ _ fun t => ?_
  have e : ‖stdAddChar i-z*stdAddChar t‖ = ‖1-z*stdAddChar (t-i)‖ := by
    rw [← one_mul ‖1-z*stdAddChar (t-i)‖,← modulus i,← norm_mul,mul_sub,mul_one,
      mul_left_comm _ z,← AddChar.map_add_eq_mul,add_sub_cancel]
  change _ = stdAddChar (i*k)*(stdAddChar ((t-i)*k)*turn 1 z δ (t-i))
  rw [← mul_assoc,← AddChar.map_add_eq_mul,← add_mul,add_sub_cancel,turn,turn,e]

theorem multiplier (ho : Odd q) (w : DirichletCharacter ℂ q → ℝ) (z : ℂ) (δ : ℝ)
    (k : ZMod q.totient) :
    ft (signal q w z δ) k = moment q w k.val * ft (turn 1 z δ) k := by
  rw [ft,moment,sum_mul]
  simp_rw [expand,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun χ _ => ?_
  obtain ⟨i,hi⟩ := label ho χ
  rw [← hi,mul_right_comm,← displacement]
  rw [ft,sum_mul]
  exact sum_congr rfl fun t _ => by rw [mul_assoc]

theorem symmetry (f : ZMod n → ℂ) (hf : ∀ t, conj (f t) = f t) (k : ZMod n) :
    ‖ft f (-k)‖ = ‖ft f k‖ := by
  rw [← Complex.norm_conj (ft f k),ft,ft,map_sum]
  simp_rw [mul_neg,negative,map_mul,hf]

end
end WaveSector
