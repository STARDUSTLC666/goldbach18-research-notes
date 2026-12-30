import GoldbachSurplus

/-!
# Legal prime divisors are visible in the profile
-/

namespace PartialCover
open Filter Finset Real ClassCapacity ProfileDivisors ProfileTransfer
  SwapAveraging CharacterTransfer SemiprimeReduction MaskCapacity PairedAsymptotic
  ReflectedCounts FractionalCover TwistLevels TwistStats CrossCover Restorable NeighborRows
open scoped Classical
noncomputable section

theorem visible :
    ∀ᶠ N : ℕ in atTop, ∀ P, band N (L N) P → ∀ p ∈ P,
      p.primeFactors ⊆ (ProfileDivisors.small N).primesLE := by
  filter_upwards [ClassParameters.levels,logpower 2 2304,
    grow.eventually (eventually_ge_atTop 32),grow₂.eventually (eventually_ge_atTop 1)]
    with N hc he hl h₀
  have ht := zero_lt_one.trans_le h₀
  intro P hp p hm
  have h₁ : 2 * ell N ≤ log (ProfileDivisors.small N) := by
    apply le_of_mul_le_mul_left _ ht
    have h₂ : L N ≤ 1152 * ell N * log (ProfileDivisors.small N) := hc.2.2.2
    linarith only [he,h₂]
  have h₂ : L N ^ 2 ≤ (ProfileDivisors.small N:ℝ) := by
    have hh : 0 < L N := by linarith
    have hh' : 0 < (ProfileDivisors.small N:ℝ) := by
      exact_mod_cast (positives h₀).2
    rw [← Real.log_le_log_iff (by positivity) hh',Real.log_pow,Nat.cast_ofNat]
    exact h₁
  have hx : p ≤ ProfileDivisors.small N := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    exact (hp p hm).2.2.2.trans ((show 32*L N ≤ L N^2 by nlinarith).trans h₂)
  intro r hr
  exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (hp p hm).1.pos
    (Nat.dvd_of_mem_primeFactors hr)).trans hx,Nat.prime_of_mem_primeFactors hr⟩

def cardinal (N : ℕ) (P S : Finset ℕ) : ℝ := (TagCover.tagged N P S).card

theorem pair {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ P Q, band N (L N) P → band N (L N) Q →
        ∀ K H : ℝ, (P.card:ℝ)*Q.card ≤ K*L N → ((P ∩ Q).card:ℝ) ≤ H →
        cardinal N P D + cardinal N Q A ≤ D.card + (32*coeff C*(4*K+2*H)+268)*base N := by
  filter_upwards [sparse hc,visible,ProfileSquares.asymptotics] with N h hv hn
  intro he D A hs ht P Q hp hq K H hk hh
  let R := fun _ : ℕ => Q
  have ha : NeighborRows.admissible N P R := ⟨hp,fun _ _ => hq⟩
  refine h he D A hs ht 1 le_rfl (positives hn.2.2.1).1
    (TagCover.tagged N P D) (TagCover.tagged N Q A) (filter_subset _ _) (filter_subset _ _)
    P R ha ?_ K H ?_ ?_
  · intro d hd a hm heq
    obtain ⟨hd',p,hp',hp''⟩ := mem_filter.mp hd
    obtain ⟨ha',hg⟩ := mem_filter.mp hm
    exact ⟨p,hp',((same_divisors (hs.1 d hd').2 (hs.2.1 a ha').2.1 heq).2 p
      (hv P hp p hp')).mp hp'',hg⟩
  · simpa [edges,R] using hk
  · simpa [loops,R,filter_mem_eq_inter] using hh

end
end PartialCover
