import GoldbachOrbitOdd

/-!
# The twisted mixed sum expands into a diagonal and congruence pairs
-/

namespace OrbitPhase
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open OrbitOdd OrbitCount TraceReflection
variable {N q : ℕ} [NeZero q]

def coef (w : ℕ → ℂ) (χ : DirichletCharacter ℂ q) (U : Finset ℕ) :=
  ∑ x ∈ U, w x * χ (x:ZMod q)

def mixed (N q : ℕ) [NeZero q] (w : ℕ → ℂ) (D A : Finset ℕ) :=
  2 * ∑ χ ∈ oddSet q,
    (conj (coef w χ (original N)) * (coef w χ D - coef w χ A)).re

def lane (V : Finset ℕ) (q : ℕ) [NeZero q] (w : ℕ → ℂ) (U : Finset ℕ) :=
  2 * ∑ χ ∈ oddSet q, (conj (coef w χ V) * coef w χ U).re

def eligible (V : Finset ℕ) (q : ℕ) := V.filter fun p => p.Coprime q

omit [NeZero q] in
theorem restrict (V : Finset ℕ) (w : ℕ → ℂ) (χ : DirichletCharacter ℂ q) :
    coef w χ (eligible V q) = coef w χ V := by
  refine sum_subset (filter_subset _ _) ?_
  intro p hp hn
  have h : χ (p:ZMod q) = 0 := MulChar.map_nonunit χ
    (fun hu => hn (mem_filter.mpr ⟨hp,(ZMod.isUnit_iff_coprime p q).mp hu⟩))
  rw [h,mul_zero]

theorem expand (V : Finset ℕ) (q : ℕ) [NeZero q] (w : ℕ → ℂ) (U : Finset ℕ) :
    lane V q w U = ∑ a ∈ U ×ˢ eligible V q, entry q w a.2 a.1 := by
  have hh (χ : DirichletCharacter ℂ q) :
      (conj (coef w χ V) * coef w χ U).re =
        ∑ a ∈ U ×ˢ eligible V q,
          (conj (w a.2) * w a.1 * (χ (a.2:ZMod q)⁻¹ * χ (a.1:ZMod q))).re := by
    rw [← restrict,coef,coef,map_sum,mul_sum,Complex.re_sum,sum_product]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_mul,Complex.re_sum]
    refine sum_congr rfl fun p hp => ?_
    rw [map_mul,TraceReflection.inverse _ (mem_filter.mp hp).2]
    congr 1
    ring
  rw [lane]
  simp_rw [hh]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [entry,kernel,mul_left_comm,← Complex.re_sum,mul_sum]
  simp only [Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero]

theorem approximate (V : Finset ℕ) (q : ℕ) [NeZero q] {w : ℕ → ℂ} (hw : ∀ x, ‖w x‖ = 1)
    (U : Finset ℕ) :
    |lane V q w U - q.totient * ((U ∩ eligible V q).card:ℝ)| ≤
      q.totient * ((links q U V).card:ℝ) := by
  have he : ∑ a ∈ U ×ˢ eligible V q, (if a.2=a.1 then (q.totient:ℝ) else 0) =
      q.totient * ((U ∩ eligible V q).card:ℝ) := by
    rw [sum_product]
    simp only [sum_ite_eq',← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul,mul_comm]
  rw [expand,← he,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (s:=U ×ˢ eligible V q) (fun a ha =>
      OrbitOdd.single (mem_filter.mp (mem_product.mp ha).2).2 hw a.1)).trans ?_)
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card ?_)) (by positivity)
  intro a ha
  obtain ⟨ha,hc⟩ := mem_filter.mp ha
  obtain ⟨hu,hp⟩ := mem_product.mp ha
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hu,(mem_filter.mp hp).1⟩,hc⟩

theorem both (q : ℕ) [NeZero q] {w : ℕ → ℂ} (hw : ∀ x, ‖w x‖ = 1)
    {D A : Finset ℕ} (hs : Shape N D A) :
    |mixed N q w D A - q.totient * ((D ∩ eligible (original N) q).card:ℝ)| ≤
      q.totient * (((cross N q D).card:ℝ) + (cross N q A).card) := by
  have he : A ∩ eligible (original N) q = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨ha,hp⟩ := mem_inter.mp hp
    exact (hs.2.1 p ha).2.2 (mem_filter.mp (mem_filter.mp hp).1).2
  have ha := approximate (original N) q hw A
  rw [he,card_empty,Nat.cast_zero,mul_zero,sub_zero] at ha
  have hh : mixed N q w D A = lane (original N) q w D - lane (original N) q w A := by
    unfold mixed lane
    simp_rw [mul_sub,Complex.sub_re,sum_sub_distrib]
    ring
  rw [hh,sub_right_comm,mul_add]
  exact (abs_sub _ _).trans (add_le_add (approximate (original N) q hw D) ha)

theorem lost {D A : Finset ℕ} (hs : Shape N D A) (hq : (q:ℝ) ≤ N) :
    |((D ∩ eligible (original N) q).card:ℝ) - D.card| ≤ 2*log N := by
  have hu : D ⊆ (D ∩ eligible (original N) q) ∪ SignalLift.losses q D := by
    intro p hp
    obtain ⟨hpr,hp'⟩ := hs.1 p hp
    by_cases hh : p.Coprime q
    · exact mem_union_left _ (mem_inter.mpr ⟨hp,mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_Ioo.mpr ⟨hpr.one_lt,hp'⟩,hpr⟩,hh⟩⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hp,hh⟩)
  have hv := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hu).trans (card_union_le _ _))
  rw [Nat.cast_add] at hv
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr
    (Nat.cast_le.mpr (card_le_card inter_subset_left)))]
  linarith only [hv,SignalLift.deleted hq (D:=D) fun d hd => (hs.1 d hd).1]

end
end OrbitPhase
