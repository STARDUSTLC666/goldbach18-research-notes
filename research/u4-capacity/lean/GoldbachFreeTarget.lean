import GoldbachFreeMoment

/-!
# Two independent forbidden classes, with a local Euler factor for coincidences
-/

namespace FreeTarget
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open PrimeFamilies SieveFamily SieveDiagonal MarkedUniform LocalCounts TruncatedProducts
  SieveMass EulerBounds ExplicitCertificates

structure Rule where
  u : ℕ → ℕ
  v : ℕ → ℕ
  parity : u 2 ≡ v 2 [MOD 2]

def Rule.bad (f : Rule) (t : ℕ) :=
  t.primesLE.filter fun p => f.u p ≡ f.v p [MOD p]

def Rule.cost (f : Rule) (N : ℕ) := E (f.bad (cutoff N))

theorem Rule.one (f : Rule) (N : ℕ) : 1 ≤ f.cost N :=
  MaskCapacity.E_ge fun _ h => (Nat.mem_primesLE.mp (mem_filter.mp h).1).2

def Rule.survives (f : Rule) (z i : ℕ) : Prop :=
  ∀ p ∈ z.primesLE, ¬i ≡ f.u p [MOD p] ∧ ¬i ≡ f.v p [MOD p]

structure Model (z : ℕ) (f : Rule) where
  M : ℕ
  b : ℕ
  even : Even M
  left : ∀ p ∈ z.primesLE, f.u p + b ≡ 0 [MOD p]
  right : ∀ p ∈ z.primesLE, f.v p + b ≡ M [MOD p]

theorem realise {z : ℕ} (hz : 2 ≤ z) (f : Rule) : Nonempty (Model z f) := by
  have hg : good z.primesLE := fun _ hp => (Nat.mem_primesLE.mp hp).2
  have crt (g : ℕ → ℕ) : ∃ b : ℕ, ∀ p ∈ z.primesLE, b ≡ g p [MOD p] := by
    let b := Nat.chineseRemainderOfFinset g (fun p => p) z.primesLE
      (fun p hp => (hg p hp).ne_zero)
      (fun p hp q hq h => (Nat.coprime_primes (hg p hp) (hg q hq)).mpr h)
    exact ⟨b,b.property⟩
  obtain ⟨b,hb⟩ := crt (fun p => p-f.u p % p)
  have hu (p : ℕ) (hp : p ∈ z.primesLE) : f.u p+b ≡ 0 [MOD p] := by
    have h := (Nat.mod_modEq (f.u p) p).symm.add (hb p hp)
    rw [Nat.add_sub_of_le (Nat.mod_lt _ (hg p hp).pos).le] at h
    exact h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))
  obtain ⟨M,hM⟩ := crt (fun p => f.v p + b)
  have h2 := Nat.mem_primesLE.mpr ⟨hz,Nat.prime_two⟩
  have he := (hM 2 h2).trans ((f.parity.symm.add_right b).trans (hu 2 h2))
  exact ⟨⟨M,b,even_iff_two_dvd.mpr (Nat.modEq_zero_iff_dvd.mp he),hu,
    fun p hp => (hM p hp).symm⟩⟩

variable {z : ℕ} {f : Rule}

theorem Model.local_eq (a : Model z f) {t : ℕ} (ht : t ≤ z) :
    (t.primesLE.filter fun p => p ∣ a.M) = f.bad t := by
  unfold Rule.bad
  apply filter_congr
  intro p hp
  have hh := PrimeWindow.nested ht hp
  have hu := a.left p hh
  have hv := a.right p hh
  rw [← Nat.modEq_zero_iff_dvd]
  exact ⟨fun h => Nat.ModEq.add_right_cancel (Nat.ModEq.refl a.b)
    (hu.trans (h.symm.trans hv.symm)),fun h => hv.symm.trans ((h.symm.add_right _).trans hu)⟩

def Model.kern (a : Model z f) (hz : 1 ≤ z) : Kernel (z^2) :=
  AveragedRow.shift ((coeffs a.even hz).kernel a.M) a.b

theorem Model.pass (a : Model z f) (hz : 1 ≤ z) {i : ℕ} (hi : f.survives z i) :
    (a.kern hz).weight i = 1 := by
  change ((coeffs a.even hz).kernel a.M).weight (i+a.b) = 1
  apply ClassProgression.survives
  intro p hp
  obtain ⟨hu,hv⟩ := hi p hp
  exact ⟨fun h => hu (Nat.ModEq.add_right_cancel (Nat.ModEq.refl a.b)
    ((Nat.modEq_zero_iff_dvd.mpr h).trans (a.left p hp).symm)),
    fun h => hv (Nat.ModEq.add_right_cancel (Nat.ModEq.refl a.b)
    (h.trans (a.right p hp).symm))⟩

theorem compare_local {N t : ℕ} (he : Even N) :
    (E t.primesLE)^2 ≤ H (odds N) t.primesLE * E (t.primesLE.filter fun p => p ∣ N) := by
  have hs : good t.primesLE := fun _ hp => (Nat.mem_primesLE.mp hp).2
  calc
    _ ≤ ∏ p ∈ t.primesLE, (1 + odds N p) * (if p ∣ N then factor p else 1) := by
      rw [E,← prod_pow]
      exact prod_le_prod₀ (fun p _ => sq_nonneg _) (fun p hp => compare_one he (hs p hp))
    _ = _ := by
      rw [prod_mul_distrib,← prod_filter]
      rfl

theorem mass :
    ∀ᶠ N : ℕ in atTop, 2 ≤ levelZ N ∧ (∀ M : ℕ, Even M →
      (Real.log N)^2 ≤ 2097152 * E ((cutoff N).primesLE.filter fun p => p ∣ M) * total M (levelZ N)) := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hx : Tendsto (fun N : ℕ => Real.exp (Real.log N / 512)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (hl.atTop_div_const (by norm_num : (0:ℝ) < 512))
  have ht : Tendsto cutoff atTop atTop := tendsto_nat_floor_atTop.comp hx
  have hw := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp ht
  filter_upwards [eventually_ge_atTop 1,hl.eventually (eventually_ge_atTop 1024),
    hx.eventually (eventually_ge_atTop 2),ht.eventually (eventually_gt_atTop 1),
    hw.eventually FactorLoss.logsum_le] with N _hn hL hX ht' hs
  refine ⟨(show 2 ≤ cutoff N from ht').trans (le_self_pow₀ ht'.le (by decide)),?_⟩
  intro M he
  change 1024 ≤ Real.log N at hL
  change FactorLoss.W (PrimeBand.primes (cutoff N)) ≤ 3 * Real.log (cutoff N) at hs
  rw [PrimeBand.primes,Nat.floor_natCast] at hs
  have h₁ := (PrimeBand.log_floor hX).1
  rw [Real.log_exp] at h₁
  change Real.log N / 512 - 1 ≤ Real.log (cutoff N) at h₁
  have h₂ : Real.log N ≤ 1024 * Real.log (cutoff N) := by linarith
  have ha := pow_le_pow_left₀ (Real.log_natCast_nonneg _) (EulerBounds.lower ht'.le) 2
  have hb := (ha.trans (compare_local he)).trans
    (mul_le_mul_of_nonneg_right (SieveMass.truncated he ht' hs)
      (zero_le_one.trans (MaskCapacity.E_ge (fun _ h => (Nat.mem_primesLE.mp (mem_filter.mp h).1).2))))
  unfold levelZ
  linarith [pow_le_pow_left₀ (Real.log_natCast_nonneg _) h₂ 2]

theorem energy :
    ∀ᶠ N : ℕ in atTop, 2 ≤ levelZ N ∧ ∀ hz : 1 ≤ levelZ N, ∀ f : Rule,
      ∀ a : Model (levelZ N) f,
      (a.kern hz).energy ≤ 2097152 * f.cost N / (Real.log N)^2 := by
  filter_upwards [mass,ProfileSquares.asymptotics] with N h hN
  refine ⟨h.1,?_⟩
  intro hz f a
  have hf := h.2 a.M a.even
  have ht : cutoff N ≤ levelZ N := by
    unfold levelZ
    rcases (cutoff N).eq_zero_or_pos with he|he
    · simp [he]
    exact le_self_pow₀ he (by decide)
  rw [a.local_eq ht] at hf
  rw [Model.kern,AveragedRow.invariant]
  refine (FiniteEnergy.Diagonal.bound (diagonal a.even hz)).trans ?_
  rw [diagonal_mass,div_le_div_iff₀ (total_pos a.even hz)
    (sq_pos_of_pos (zero_lt_one.trans_le hN.2.1)),one_mul]
  exact hf

end
end FreeTarget
