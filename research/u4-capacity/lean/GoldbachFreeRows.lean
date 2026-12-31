import GoldbachFreeTransfer

/-!
# Semiprime rows for arbitrary kernels on the divided input
-/

namespace FreeRows
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

open PrimeBand WeightedCore

def rowWeight {Q : ℕ} (u m : ℕ) (k : Kernel Q) (n : ℕ) :=
  if n % m = u then k.weight (n/m) else 0

theorem nn {Q : ℕ} (u m : ℕ) (k : Kernel Q) (n : ℕ) : 0 ≤ rowWeight u m k n := by
  unfold rowWeight
  split
  · exact k.positive _
  exact le_rfl

def cutoff {Q : ℕ} (N u m : ℕ) (k : Kernel Q) (a : ℕ) :=
  if a < N then rowWeight u m k a else 0

theorem row {N m Q p : ℕ} (u : ℕ) (k : Kernel Q)
    (hm : 1 ≤ m) (hp : p.Prime) (hmp : m < p) (hbig : Q < p) :
    (∑ r ∈ range (N/p+1), cutoff N u m k (p*r)) ≤
      ((N/(p*m)+1:ℕ):ℝ) * k.energy + (Q:ℝ)^4 := by
  let R := N/(p*m)+1
  let S := (range (N/p+1)).filter fun r => p*r < N ∧ (p*r) % m = u
  have hex : ∃ j : ℕ, ∀ r ∈ S, r % m = j := by
    rcases eq_empty_or_nonempty S with h|⟨s,hs⟩
    · exact ⟨0,by simp [h]⟩
    have h (t : ℕ) (ht : t ∈ S) : (p*t) % m = u := (mem_filter.mp ht).2.2
    have hc := hp.coprime_iff_not_dvd.mpr (fun hd => hmp.not_ge (Nat.le_of_dvd hm hd))
    exact ⟨s % m,fun r hr => Nat.ModEq.cancel_left_of_coprime hc.symm
      (show p*r ≡ p*s [MOD m] from (h r hr).trans (h s hs).symm)⟩
  obtain ⟨j,hj⟩ := hex
  let t := p*j/m
  let F (i : ℕ) := k.weight (p*i + t)
  have hcoord (r : ℕ) (hr : r ∈ S) : p*r/m = p*(r/m)+t := by
    have h : p*r = p*j + m*(p*(r/m)) := by
      rw [← hj r hr,show m*(p*(r/m)) = p*(m*(r/m)) by ring,← mul_add,Nat.mod_add_div]
    rw [h,Nat.add_mul_div_left _ _ hm,Nat.add_comm]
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
  have heq : (∑ r ∈ range (N/p+1), cutoff N u m k (p*r)) =
      ∑ r ∈ S, k.weight (p*r/m) := by
    unfold S
    rw [sum_filter]
    apply sum_congr rfl
    intro r _
    unfold cutoff rowWeight
    split_ifs <;> first | rfl | tauto
  rw [heq]
  have h := sum_le_sum_of_injOn (fun r => r/m)
    (f:=fun r => k.weight (p*r/m)) (g:=F) hi hmap
    (fun r hr => (congrArg k.weight (hcoord r hr)).le)
    (fun _ _ _ => k.positive _)
  have hc (q : ℕ) (hq : q ∈ Icc 1 Q) : p.Coprime q :=
    hp.coprime_iff_not_dvd.mpr fun h =>
      ((mem_Icc.mp hq).2.trans_lt hbig).not_ge (Nat.le_of_dvd (mem_Icc.mp hq).1 h)
  exact h.trans (ClassProgression.progression k p t R hc)

theorem sum_rows {C E : ℝ} {N Q m : ℕ} {A : Finset ℕ} (u : ℕ)
    (hm : 1 ≤ m)
    (hmp : (m:ℝ) ≤ lower C N) (hq : ((Q:ℕ):ℝ) ≤ lower C N)
    (hmN : (m:ℝ) ≤ Real.sqrt N)
    (hl : 1 ≤ Real.log N) (hlog : Real.log N/3 ≤ Real.log (lower C N))
    (ha : ∀ a ∈ A, a < N) (k : Kernel Q)
    (hE : 0 ≤ E) (he : k.energy ≤ E) :
    (∑ a ∈ core C N A, rowWeight u m k a) ≤
      (6*(N:ℝ)/Real.log N)*E*PrimeBand.weight (lower C N) (Real.sqrt N) / m +
      Real.sqrt N*((Q:ℕ):ℝ)^4 := by
  let B := band (lower C N) (Real.sqrt N)
  have hy : 0 < lower C N := lt_of_lt_of_le (by positivity) hmp
  have hcov (a : ℕ) (h : a ∈ core C N A) :
      ∃ p r : ℕ, p.Prime ∧ p ≤ r ∧ p*r=a ∧ lower C N < p ∧ a ≤ N := by
    obtain ⟨ha',p,r,hp,_,hle,rfl,hlo,_⟩ := mem_core.mp h
    exact ⟨p,r,hp,hle,rfl,hlo,(ha _ ha').le⟩
  have hx := cover hy hcov (cutoff N u m k) (by
    intro a; unfold cutoff; split; exact nn _ _ _ _; exact le_rfl)
  rw [sum_congr (s₁:=core C N A) rfl (g:=fun a => rowWeight u m k a)
    (fun a h => show cutoff N u m k a = _ from ite_eq_left (ha a (mem_core.mp h).1))] at hx
  refine hx.trans ?_
  have row (p : ℕ) (hp : p ∈ B) :
      (∑ r ∈ range (N/p+1), cutoff N u m k (p*r)) ≤
        ((6*(N:ℝ)/Real.log N)*E/m)*(Real.log p/p) + ((Q:ℕ):ℝ)^4 := by
    obtain ⟨hlo,hup,hpr⟩ := (mem_band hy.le (Real.sqrt_nonneg _)).mp hp
    have h₁ : m < p := by exact_mod_cast hmp.trans_lt hlo
    have h₂ : Q < p := by exact_mod_cast hq.trans_lt hlo
    refine (FreeRows.row u k hm hpr h₁ h₂).trans (add_le_add_left ?_ _)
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
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (band_size (y:=lower C N)
    (Real.sqrt_nonneg _)) (by positivity))

end
end FreeRows
