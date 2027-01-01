import GoldbachTraceReflection

/-!
# Count low-conductor characters without summing over all moduli
-/

namespace TraceConductors
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ArithmeticFunction.vonMangoldt ComplexConjugate
noncomputable section

open DivisorMoments TraceReflection

variable {N : ℕ} [NeZero N]

def low (N : ℕ) [NeZero N] :=
  (other N).filter fun χ => χ.conductor * tau N * (log N)^8 ≤ (N.totient:ℝ)

def high (N : ℕ) [NeZero N] := other N \ low N

theorem member {χ : DirichletCharacter ℂ N} :
    χ ∈ high N ↔ χ ≠ 1 ∧ (N.totient:ℝ) < χ.conductor * tau N * (log N)^8 := by
  constructor
  · intro h
    obtain ⟨hx,hf⟩ := Finset.mem_sdiff.mp h
    exact ⟨(mem_erase.mp hx).1,lt_of_not_ge fun hp => hf (mem_filter.mpr ⟨hx,hp⟩)⟩
  rintro ⟨hx,hh⟩
  exact Finset.mem_sdiff.mpr ⟨mem_erase.mpr ⟨hx,mem_univ _⟩,fun h =>
    hh.not_ge (mem_filter.mp h).2⟩

theorem fiber (S : Finset (DirichletCharacter ℂ N)) {d : ℕ} (hd : d ∣ N) :
    (S.filter fun χ => χ.conductor = d).card ≤ d := by
  have : NeZero d := ⟨fun h => (NeZero.ne N) (by simpa [h] using hd)⟩
  have h : S.filter (fun χ => χ.conductor = d) ⊆
      (univ : Finset (DirichletCharacter ℂ d)).image (DirichletCharacter.changeLevel hd) := by
    intro χ hχ
    have hf := χ.factorsThrough_conductor
    rw [(mem_filter.mp hχ).2] at hf
    obtain ⟨_,χ₀,h₀⟩ := hf
    exact mem_image.mpr ⟨χ₀,mem_univ _,h₀.symm⟩
  refine (card_le_card h).trans (card_image_le.trans ?_)
  rw [card_univ,← Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  exact Nat.totient_le d

theorem size_phi (N : ℕ) [NeZero N] :
    ((low N).card:ℝ) * (log N)^8 ≤ N.totient := by
  have ht : 0 < tau N := by
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr (NeZero.ne N)⟩)
  let S := low N
  have hdiv : ∀ χ ∈ S, χ.conductor ∈ N.divisors :=
    fun χ _ => Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level,NeZero.ne N⟩
  have hcard : S.card = ∑ d ∈ N.divisors, (S.filter fun χ => χ.conductor = d).card :=
    card_eq_sum_card_fiberwise (f:=fun χ : DirichletCharacter ℂ N => χ.conductor) (s:=S)
      (t:=N.divisors) (fun {χ} hx => hdiv χ hx)
  have h (d : ℕ) (hd : d ∈ N.divisors) :
      ((S.filter fun χ => χ.conductor = d).card:ℝ) * (log N)^8 * tau N ≤ N.totient := by
    rcases eq_empty_or_nonempty (S.filter fun χ => χ.conductor = d) with he|⟨χ,hχ⟩
    · simp [he]
    obtain ⟨hi,hχ'⟩ := mem_filter.mp hχ
    have hh := (mem_filter.mp hi).2
    rw [hχ'] at hh
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (fiber S (Nat.mem_divisors.mp hd).1)) ht.le) (by positivity)).trans hh
  have hv := sum_le_sum h
  rw [← sum_mul,← sum_mul,← Nat.cast_sum,← hcard,sum_const,nsmul_eq_mul] at hv
  apply le_of_mul_le_mul_right _ ht
  rw [mul_comm (N.totient:ℝ)]
  exact hv

theorem size (N : ℕ) [NeZero N] :
    ((low N).card:ℝ) * (log N)^8 ≤ N :=
  (size_phi N).trans (Nat.cast_le.mpr (Nat.totient_le _))

theorem phi (N : ℕ) [NeZero N] : (N:ℝ) ≤ N.totient * tau N := by
  have h : N ≤ N.totient * N.divisors.card := by
    calc
      N = ∑ d ∈ N.divisors, d.totient := (Nat.sum_totient N).symm
      _ ≤ ∑ _d ∈ N.divisors, N.totient := sum_le_sum fun d hd =>
        Nat.le_of_dvd (Nat.totient_pos.mpr (NeZero.pos N))
          (Nat.totient_dvd_of_dvd (Nat.mem_divisors.mp hd).1)
      _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]
  unfold tau
  exact_mod_cast h

end
end TraceConductors
