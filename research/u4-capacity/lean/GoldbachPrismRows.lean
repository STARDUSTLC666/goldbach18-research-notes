import GoldbachRelayPower
import PrismOAI

/-!
# A finite large sieve for a union of dilated rows
-/

namespace PrismRows
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open OAI.Ostmann.Supply OAI.Ostmann.Supply.CompletionCounting

open OAI.Ostmann

def freq {q : ℕ} [NeZero q] (S : Finset ℕ) (u : (ZMod q)ˣ) : ℂ :=
  ∑ i ∈ S, ZMod.stdAddChar ((u:ZMod q) * (i:ZMod q))

def energy (S : Finset ℕ) (q : ℕ) := (S.card:ℝ)^2 * primitiveEnergy S q
def total (Q : ℕ) (S : Finset ℕ) := ∑ q ∈ Icc 1 Q, energy S q
def strip (S : Finset ℕ) (p : ℕ) := S.filter (fun n => n.minFac = p)

variable {N M Q q p : ℕ} {S P : Finset ℕ}

theorem formula (S : Finset ℕ) (q : ℕ) [NeZero q] :
    energy S q = ∑ u : (ZMod q)ˣ, ‖freq S u‖ ^ 2 := by
  rw [energy,primitiveEnergy_eq,mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [normalizedExpSum_eq_normalizedCharSum,normalizedCharSum,norm_div,Complex.norm_natCast]
  rcases S.eq_empty_or_nonempty with h|h
  · simp [h,freq]
  have hs : (0:ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr h)
  unfold freq
  field_simp

theorem nonneg (S : Finset ℕ) (q : ℕ) : 0 ≤ energy S q :=
  mul_nonneg (sq_nonneg _) (primitiveEnergy_nonneg _ _)

theorem compare (hs : S ⊆ range M) (q : ℕ) [NeZero q] :
    energy S q ≤ ∑ h ∈ reducedNumerators q,
      ‖additiveSieveSum (fun i : Fin M => if i.val ∈ S then 1 else 0) 0 q h‖ ^ 2 := by
  rw [formula]
  refine sum_le_sum_of_injOn (fun u => (u : ZMod q).val) ?_
    (image_subset_iff.mpr ?_) ?_ (fun _ _ _ => sq_nonneg _)
  · intro u _ v _ h
    exact Units.ext (ZMod.val_injective q h)
  · intro u _
    refine mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),?_⟩
    rw [← ZMod.isUnit_iff_coprime,ZMod.natCast_zmod_val]
    exact u.isUnit
  intro u _
  let g := fun i : ℕ => if i ∈ S then (1:ℂ) else 0
  let F := fun i : ℕ => g i * sieveAdditivePhase q (u:ZMod q).val (0 + (i:ℤ))
  have h : additiveSieveSum (fun i : Fin M => g i.val) 0 q (u:ZMod q).val = freq S u := by
    change (∑ i : Fin M, F i.val) = _
    rw [Fin.sum_univ_eq_sum_range F M]
    simp only [F,g,ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs]
    refine sum_congr rfl fun i _ => ?_
    rw [stdAddChar_mul_nat_eq_exp,sieveAdditivePhase]
    congr 1
    push_cast
    ring
  exact le_of_eq (congrArg (fun z : ℂ => ‖z‖^2) h.symm)

theorem large (hs : S ⊆ range M) (hm : 1 ≤ M) (hq : 1 ≤ Q) :
    total Q S ≤ ((M:ℝ)+(Q:ℝ)^2)*S.card := by
  let g := fun i : ℕ => if i ∈ S then (1:ℂ) else 0
  have hh : (∑ i : Fin M, ‖g i.val‖^2) = (S.card:ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => ‖g i‖^2) M]
    have e (i : ℕ) : ‖g i‖^2 = if i ∈ S then (1:ℝ) else 0 := by
      by_cases h : i ∈ S <;> simp [g,h]
    simp only [e,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs]
    simp
  have ht := publishedAdditiveLargeSieve M Q hm hq 0 (fun i => g i.val)
  rw [hh] at ht
  refine le_trans (sum_le_sum ?_) ht
  intro q hq
  have : NeZero q := ⟨Nat.ne_of_gt (mem_Icc.mp hq).1⟩
  exact compare hs q

theorem scale_invariant (hp : p.Prime) (hd : ∀ x ∈ S, p ∣ x)
    (q : ℕ) [NeZero q] (hq : q < p) :
    energy S q = energy (S.image (fun n => n/p)) q := by
  have hi : Set.InjOn (fun n => n/p) ↑S := by
    intro i h j k e
    exact (Nat.mul_div_cancel' (hd i h)).symm.trans
      ((congrArg (p*·) e).trans (Nat.mul_div_cancel' (hd j k)))
  have hc : p.Coprime q := hp.coprime_iff_not_dvd.mpr
    (fun h => hq.not_ge (Nat.le_of_dvd (NeZero.pos q) h))
  obtain ⟨v,hv⟩ := (ZMod.isUnit_iff_coprime p q).mpr hc
  rw [formula,formula]
  refine Fintype.sum_equiv (Equiv.mulRight v) _ _ fun u => ?_
  congr 2
  unfold freq
  rw [sum_image hi]
  refine sum_congr rfl fun i h => ?_
  change _ = ZMod.stdAddChar (((u*v : (ZMod q)ˣ):ZMod q) * ((i/p:ℕ):ZMod q))
  rw [Units.val_mul,hv,mul_assoc,← Nat.cast_mul,Nat.mul_div_cancel' (hd i h)]

theorem row_bound (hs : S ⊆ range N) (hp : p.Prime) (hd : ∀ x ∈ S, p ∣ x)
    (hpn : (p:ℝ) ≤ sqrt N) (hq : 1 ≤ Q) (hb : Q < p)
    (hsq : (Q:ℝ)^2 ≤ sqrt N) :
    (p:ℝ)*total Q S ≤ 3*N*S.card := by
  let Y := S.image (fun n => n/p)
  have hy : Y ⊆ range (N/p+1) := by
    intro y h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (hs hx)).le))
  have he : total Q S = total Q Y := by
    refine sum_congr rfl fun q h => ?_
    have : NeZero q := ⟨Nat.ne_of_gt (mem_Icc.mp h).1⟩
    exact scale_invariant hp hd q ((mem_Icc.mp h).2.trans_lt hb)
  have h₁ := (mul_le_mul_of_nonneg_right hpn (sqrt_nonneg _)).trans_eq
    (mul_self_sqrt (Nat.cast_nonneg _))
  have h₂ : (p:ℝ)*(Q:ℝ)^2 ≤ N := (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)).trans h₁
  have h₃ : (p:ℝ) ≤ N := (le_mul_of_one_le_right (Nat.cast_nonneg _)
    ((by exact_mod_cast hp.pos : (1:ℝ) ≤ p).trans hpn)).trans h₁
  have h₄ : (p:ℝ)*((N/p:ℕ):ℝ) ≤ N := by exact_mod_cast Nat.mul_div_le N p
  rw [he]
  refine (mul_le_mul_of_nonneg_left (large hy (Nat.succ_pos _) hq) (Nat.cast_nonneg _)).trans ?_
  rw [← mul_assoc,Nat.cast_add,Nat.cast_one]
  exact mul_le_mul (by linarith only [h₂,h₃,h₄])
    (Nat.cast_le.mpr card_image_le) (Nat.cast_nonneg _) (by positivity)


theorem combine (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (h : ∀ x ∈ S, x.minFac ∈ P) (q : ℕ) [NeZero q] :
    energy S q ≤ (∑ p ∈ P, (1:ℝ)/p) * ∑ p ∈ P, p * energy (strip S p) q := by
  have he (u : (ZMod q)ˣ) : freq S u = ∑ p ∈ P, freq (strip S p) u :=
    (sum_fiberwise_of_maps_to h _).symm
  have h₁ (u : (ZMod q)ˣ) : ‖freq S u‖^2 ≤
      (∑ p ∈ P, (1:ℝ)/p) * ∑ p ∈ P, p * ‖freq (strip S p) u‖^2 := by
    rw [he]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul P (fun _ _ => by positivity)
      (fun _ _ => by positivity) (fun p hq => ?_)
    have ht : 0 < (p:ℝ) := Nat.cast_pos.mpr (hp p hq).pos
    rw [one_div,inv_mul_cancel_left₀ ht.ne']
  rw [formula]
  refine (sum_le_sum (s:=univ) fun u _ => h₁ u).trans_eq ?_
  rw [← mul_sum,sum_comm (s:=univ) (t:=P)]
  simp_rw [← mul_sum,formula]

theorem aggregate (hs : S ⊆ range N)
    (hp : ∀ p ∈ P, p.Prime ∧ Q < p ∧ (p:ℝ) ≤ sqrt N)
    (h : ∀ x ∈ S, x.minFac ∈ P) (hq : 1 ≤ Q) (hsq : (Q:ℝ)^2 ≤ sqrt N) :
    total Q S ≤ (∑ p ∈ P, (1:ℝ)/p) * (3*N*S.card) := by
  have hb (q : ℕ) (hu : q ∈ Icc 1 Q) : energy S q ≤
      (∑ p ∈ P, (1:ℝ)/p) * ∑ p ∈ P, p * energy (strip S p) q := by
    have : NeZero q := ⟨Nat.ne_of_gt (mem_Icc.mp hu).1⟩
    exact combine P (fun p k => (hp p k).1) h q
  refine (sum_le_sum hb).trans ?_
  rw [← mul_sum,sum_comm (s:=Icc 1 Q) (t:=P)]
  refine mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun _ _ => by positivity)
  have hu (p : ℕ) (hi : p ∈ P) :
      (∑ q ∈ Icc 1 Q, p * energy (strip S p) q) ≤ 3*N*(strip S p).card := by
    obtain ⟨hpr,hQ,ht⟩ := hp p hi
    rw [← mul_sum]
    exact row_bound ((filter_subset _ S).trans hs) hpr
      (fun x hx => (mem_filter.mp hx).2 ▸ Nat.minFac_dvd x) ht hq hQ hsq
  refine (sum_le_sum hu).trans_eq ?_
  rw [← mul_sum,← Nat.cast_sum]
  have hk : ∑ p ∈ P, (strip S p).card = S.card := by
    simpa [strip] using (sum_fiberwise_of_maps_to h (fun _ => (1:ℕ)))
  rw [hk]

end
end PrismRows
