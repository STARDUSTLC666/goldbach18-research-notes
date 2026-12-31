import GoldbachRemaining

/-!
# Separate the representative of a congruence from the size of the swap

SliceRows uses N for both. Here N truncates the semiprime sum and U ≥ N
specifies its congruence. The row coordinate is evaluated at U, but the
range of indices and the error are still controlled by N.
-/

namespace OffsetRows
open Finset Real ClassLift SliceKernel PeriodicSieve PrimeBand
  SemiprimeReduction WeightedCore ProfileTransfer
open scoped Classical
noncomputable section

def cutoff {Q : ℕ} (N R m : ℕ) (k : Kernel Q) (a : ℕ) :=
  if a < N then weighted R m k a else 0

theorem row {N U m Q p : ℕ} (hU : N ≤ U) (k : Kernel Q)
    (hm : 1 ≤ m) (hp : p.Prime) (hmp : m < p) (hbig : Q < p) :
    (∑ r ∈ range (N/p+1), cutoff N U m k (p*r)) ≤
      ((N/(p*m)+1:ℕ):ℝ) * k.energy + (Q:ℝ)^4 := by
  let R := N/(p*m)+1
  let S := (range (N/p+1)).filter fun r => p*r < N ∧ m ∣ U-p*r
  have hsub : S ⊆ SliceRows.rowSet U m p := by
    intro r hr
    obtain ⟨hr',h₁,h₂⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hr').trans_le
      (Nat.add_le_add_right (Nat.div_le_div_right hU) _)),h₁.trans_le hU,h₂⟩
  have hex : ∃ j : ℕ, ∀ r ∈ S, r % m = j := by
    rcases eq_empty_or_nonempty S with h|⟨s,hs⟩
    · exact ⟨0,by simp [h]⟩
    have h (t : ℕ) (ht : t ∈ S) : p*t ≡ U [MOD m] := by
      obtain ⟨_,hl,hd⟩ := mem_filter.mp (hsub ht)
      exact (Nat.modEq_iff_dvd' hl.le).mpr hd
    have hc := hp.coprime_iff_not_dvd.mpr (fun hd => hmp.not_ge (Nat.le_of_dvd hm hd))
    exact ⟨s % m,fun r hr => Nat.ModEq.cancel_left_of_coprime hc.symm
      ((h r hr).trans (h s hs).symm)⟩
  obtain ⟨j,hj⟩ := hex
  let t := start Q m p j ((U-p*j)/m) + T Q m * (m*(p*j/m))
  let F (i : ℕ) := k.weight (slope Q m p * i + t)
  have hi : Set.InjOn (fun r => r/m) (S : Set ℕ) := by
    intro r hr s hs he
    change r/m = s/m at he
    calc
      r = r % m + m*(r/m) := (Nat.mod_add_div r m).symm
      _ = s := by rw [hj _ hr,← hj _ hs,he,Nat.mod_add_div]
  have hmap : S.image (fun r => r/m) ⊆ range R := by
    apply image_subset_iff.mpr
    intro r hr
    have h₁ : r ≤ N/p := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hr).1)
    unfold R; rw [← Nat.div_div_eq_div_mul]
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right h₁))
  have heq : (∑ r ∈ range (N/p+1), cutoff N U m k (p*r)) =
      ∑ r ∈ S, k.weight (SliceKernel.lift U Q m (p*r)) := by
    unfold S
    rw [sum_filter]
    apply sum_congr rfl
    intro r _
    unfold cutoff weighted
    split_ifs <;> first | rfl | tauto
  rw [heq]
  have h := sum_le_sum_of_injOn (fun r => r/m)
    (f:=fun r => k.weight (SliceKernel.lift U Q m (p*r))) (g:=F) hi hmap
    (fun r hr => (congrArg k.weight (SliceRows.coordinate Q hm hp (hsub hr) (hj r hr))).le)
    (fun _ _ _ => k.positive _)
  exact h.trans (ClassProgression.progression _ _ _ R (step_coprime hm hp hbig))

theorem sum_rows {C E : ℝ} {N U Q m : ℕ} {A : Finset ℕ} (hU : N ≤ U)
    (hm : 1 ≤ m)
    (hmp : (m:ℝ) ≤ lower (C+1) N) (hq : ((Q:ℕ):ℝ) ≤ lower (C+1) N)
    (hmN : (m:ℝ) ≤ Real.sqrt N)
    (hl : 1 ≤ Real.log N) (hlog : Real.log N/3 ≤ Real.log (lower (C+1) N))
    (ha : ∀ a ∈ A, a < N) (k : Kernel Q)
    (hE : 0 ≤ E) (he : k.energy ≤ E) :
    (∑ a ∈ balanced C N A, weighted U m k a) ≤
      (6*(N:ℝ)/Real.log N)*E*PrimeBand.weight (lower (C+1) N) (Real.sqrt N) / m +
      Real.sqrt N*((Q:ℕ):ℝ)^4 := by
  let B := band (lower (C+1) N) (Real.sqrt N)
  have hy : 0 < lower (C+1) N := lt_of_lt_of_le (by positivity) hmp
  have hcov (a : ℕ) (h : a ∈ balanced C N A) :
      ∃ p r : ℕ, p.Prime ∧ p ≤ r ∧ p*r=a ∧ lower (C+1) N < p ∧ a ≤ N := by
    obtain ⟨ha',p,r,hp,_,hle,rfl,hlo,_⟩ := mem_core.mp h
    exact ⟨p,r,hp,hle,rfl,hlo,(ha _ ha').le⟩
  have hx := cover hy hcov (cutoff N U m k) (by
    intro a; unfold cutoff; split; exact SliceKernel.nonneg _ _ _ _; exact le_rfl)
  rw [sum_congr (s₁:=balanced C N A) rfl (g:=fun a => weighted U m k a)
    (fun a h => show cutoff N U m k a = _ from ite_eq_left (ha a (mem_core.mp h).1))] at hx
  refine hx.trans ?_
  have row (p : ℕ) (hp : p ∈ B) :
      (∑ r ∈ range (N/p+1), cutoff N U m k (p*r)) ≤
        ((6*(N:ℝ)/Real.log N)*E/m)*(Real.log p/p) + ((Q:ℕ):ℝ)^4 := by
    obtain ⟨hlo,hup,hpr⟩ := (mem_band hy.le (Real.sqrt_nonneg _)).mp hp
    have h₁ : m < p := by exact_mod_cast hmp.trans_lt hlo
    have h₂ : Q < p := by exact_mod_cast hq.trans_lt hlo
    refine (OffsetRows.row hU k hm hpr h₁ h₂).trans (add_le_add_left ?_ _)
    have hpos : (0:ℝ) < p := hy.trans hlo
    have hR : ((N/(p*m)+1:ℕ):ℝ) ≤ 2*N/(p*(m:ℝ)) := by
      have hpm : (p:ℝ)*m ≤ N := (mul_le_mul hup hmN (by positivity)
        (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (by positivity))
      have hh : (1:ℝ) ≤ (N:ℝ)/(p*(m:ℝ)) := (one_le_div (by positivity)).mpr hpm
      have hv := Nat.cast_div_le (α:=ℝ) (m:=N) (n:=p*m)
      rw [Nat.cast_mul] at hv
      rw [Nat.cast_add,Nat.cast_one,mul_div_assoc]
      linarith only [hh,hv]
    refine ((mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hR hE)).trans ?_
    have hpL := hlog.trans (Real.log_le_log hy hlo.le)
    have := zero_lt_one.trans_le hl
    rw [show (6*(N:ℝ)/Real.log N)*E/m*(Real.log p/p) =
      (6*(N:ℝ)/Real.log N*(Real.log p/p)/m)*E by ring]
    apply mul_le_mul_of_nonneg_right _ hE
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hpL (Nat.cast_nonneg (α:=ℝ) N)]
  refine (sum_le_sum row).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,div_mul_eq_mul_div]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (band_size (y:=lower (C+1) N)
    (Real.sqrt_nonneg _)) (by positivity))

end
end OffsetRows
