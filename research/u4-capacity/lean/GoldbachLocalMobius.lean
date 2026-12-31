import GoldbachLocalSieve

/-!
# Inclusion and exclusion localized to a single congruence class
-/

namespace LocalMobius
open Filter Finset Real PrimeFamilies ProfileDivisors DivisorMoments
  PeriodicSieve CharacterTransfer SemiprimeReduction SwapAveraging LocalSieve
open scoped Classical
noncomputable section

def mask (N : ℕ) (J : Finset ℕ) (d n : ℕ) : ℝ :=
  if d ∣ value J ∧ n ≡ N [MOD d] then ArithmeticFunction.moebius d else 0

def cutoff (N : ℕ) (J : Finset ℕ) (n : ℕ) := ∑ d ∈ Icc 1 (level N), mask N J d n

def exactAt (N : ℕ) (J : Finset ℕ) (n : ℕ) : ℝ := if rough N J n then 1 else 0

theorem identity (g : ℕ) :
    ∑ d ∈ g.divisors, (ArithmeticFunction.moebius d : ℝ) = if g = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f g)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R:=ℝ))
  simpa only [ArithmeticFunction.coe_mul_zeta_apply,ArithmeticFunction.intCoe_apply,
    ArithmeticFunction.one_apply] using h

theorem common {N n : ℕ} {J : Finset ℕ} (h : tiny N J) :
    (value J).gcd (N-n) = 1 ↔ rough N J n := by
  have hg := primes h
  constructor
  · intro he p hp hd
    have hp' : p ∣ value J := Finset.dvd_prod_of_mem _ hp
    have h₁ := Nat.dvd_gcd hp' hd
    rw [he] at h₁
    exact (hg p hp).not_dvd_one h₁
  intro hr
  change (value J).Coprime (N-n)
  by_contra hn
  obtain ⟨p,hp,hd,hp'⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  have hv := Nat.mem_primeFactors.mpr ⟨hp,hd,hg.pos.ne'⟩
  rw [hg.pf] at hv
  exact hr _ hv hp'

theorem error :
    ∀ᶠ N : ℕ in atTop, ∀ J : Finset ℕ, tiny N J → ∀ n < N,
      |exactAt N J n - cutoff N J n| ≤ tail N n := by
  filter_upwards [LocalSieve.short] with N hs
  intro J hJ n hn
  let g := (value J).gcd (N-n)
  have hp : 0 < g := Nat.gcd_pos_of_pos_right _ (Nat.sub_pos_of_lt hn)
  let T := g.divisors.filter (fun d => d ≤ level N)
  have ht : T ⊆ g.divisors := filter_subset _ _
  have he : (Icc 1 (level N)).filter (fun d => d ∣ value J ∧ n ≡ N [MOD d]) = T := by
    ext d
    rw [mem_filter,mem_Icc,mem_filter,Nat.modEq_iff_dvd' hn.le]
    exact ⟨fun h => ⟨Nat.mem_divisors.mpr ⟨Nat.dvd_gcd h.2.1 h.2.2,hp.ne'⟩,h.1.2⟩,
      fun h => ⟨⟨Nat.pos_of_mem_divisors h.1,h.2⟩,Nat.dvd_gcd_iff.mp (Nat.dvd_of_mem_divisors h.1)⟩⟩
  have hx : exactAt N J n = ∑ d ∈ g.divisors, (ArithmeticFunction.moebius d:ℝ) := by
    rw [identity,exactAt]
    by_cases h : rough N J n
    · rw [ite_eq_left h,ite_eq_left ((common hJ).mpr h)]
    rw [ite_eq_right h,ite_eq_right (mt (common hJ).mp h)]
  have hcut : cutoff N J n = ∑ d ∈ T, (ArithmeticFunction.moebius d:ℝ) := by
    unfold cutoff mask
    rw [← sum_filter,he]
  rw [hx,hcut,← sum_sdiff_eq_sub ht,tail]
  split
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    have h₀ (d : ℕ) (_ : d ∈ g.divisors \ T) : |(ArithmeticFunction.moebius d:ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=d)
    refine (sum_le_sum h₀).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact (Nat.cast_le.mpr (card_le_card (show g.divisors \ T ⊆ g.divisors from sdiff_subset))).trans
      (tau_mono (Nat.sub_pos_of_lt hn) (Nat.gcd_dvd_right _ _))
  next h =>
    have hsub : g.divisors ⊆ T := by
      intro d hd
      obtain ⟨h₁,h₂⟩ := Nat.dvd_gcd_iff.mp (Nat.dvd_of_mem_divisors hd)
      exact mem_filter.mpr ⟨hd,hs J hJ (N-n) (Nat.sub_pos_of_lt hn) (not_lt.mp h) d h₁ h₂⟩
    rw [sdiff_eq_empty_iff_subset.mpr hsub,sum_empty,abs_zero]

end
end LocalMobius
