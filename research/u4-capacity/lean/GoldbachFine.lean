import GoldbachPropagate
import GoldbachWidth
import GoldbachCriterion

/-!
# A list of logarithmic primes and a test exponent arbitrarily close to two
-/

namespace FineList
open Finset Filter Real TwistLevels TwistMask RoundApply RoundTests LocalStrip
  RestrictedStock NarrowLayers FineScale PairedBound CharacterTransfer ResidueSwap
  SwapAveraging SemiprimeReduction ShortStock LocalWeight TwistStats TwistBoost
  MarkedSwap TagCover MaskCapacity
open scoped Classical
noncomputable section

def event (N : ℕ) (C : ℝ) (P : Finset ℕ) : Prop :=
  ∃ S T, Shape N S T ∧ Tests C N S T ∧ layout N S T ∧
    covers N P (S \ representations N) ∧ covers N P T ∧
    P.card * MaskCapacity.base N ≤ 17179869184*S.card

theorem place {N : ℕ} {P S T : Finset ℕ} (hp : band N (L N) P)
    (h : placed N (fun n => ∃ p ∈ P, p ∣ N-n) S T) :
    layout N S T ∧ covers N P (S \ representations N) ∧ covers N P T := by
  have f (n : ℕ) (hn : ¬(N-n).Prime) (hh : ∃ p ∈ P, p ∣ N-n) : marked N n := by
    obtain ⟨p,hp',hd⟩ := hh
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hp p hp'
    exact ⟨hn,p,h₁,h₂,h₃,h₄,hd⟩
  refine ⟨⟨h.1,?_,?_⟩,?_,fun a ha => (h.2.2 a ha).2.2⟩
  · intro d hd
    exact (h.2.1 d hd).imp_right fun hh => ⟨hh.1,f d hh.2.1 hh.2.2⟩
  · intro a ha
    have hh := h.2.2 a ha
    exact ⟨hh.1,f a hh.2.1 hh.2.2⟩
  · intro d hd
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hd
    exact ((h.2.1 d hm).resolve_left hn).2.2

theorem alternative (a : ℕ) {ε M : ℝ} (hε : 0 < ε) (hM : 1 ≤ M) :
    ∀ᶠ N : ℕ in atTop, ((representations N).card:ℝ) ≤ allowance N a ε →
      ∀ P : Finset ℕ, band N (L N) P → 0 < P.card → (P.card:ℝ) ≤ M*ell N →
        Cross N a (Focus.scope N P (Focus.depth N M)) ∨ event N (index a ε) P := by
  obtain ⟨K,hK,h⟩ := analytic
  filter_upwards [h,supply,rules a hε,background a hε K,Focus.width M,
    FineScale.enough a hε K M,TwistLevels.levels,
    grow.eventually (eventually_ge_atTop 64),grow₂.eventually (eventually_ge_atTop M),
    power 2 1024,SingleProgression.legal_size,eventually_ge_atTop 1]
    with N ha hs hcost hb hwidth hen hlevels hl he hsize hn hn'
  intro hr P hP hp hps
  refine or_iff_not_imp_left.mpr fun hz => ?_
  let U := Focus.scope N P (Focus.depth N M)
  have hu : ∀ q, U q → (q:ℝ) ≤ N := fun q hq => (hwidth P hP q hq).2
  obtain ⟨A,D,hstock,hA,hD⟩ := hs a U K hK hu (ha a U hu (Focus.closed hP _) hz)
  obtain ⟨r,h₁,h₂,h₃,_⟩ := hlevels
  have hpos : 0 < L N := by linarith
  have hps' : (P.card:ℝ) ≤ ell N^2 := hps.trans (by nlinarith)
  obtain ⟨t,ht,hmt,hcard⟩ := TagLift.tune hps' r h₁
  have hc : (4:ℝ)^t ≤ M*ell N := by
    rcases hcard with ht|ht
    · rw [ht,pow_zero]
      exact one_le_mul_of_one_le_of_one_le hM (hM.trans he)
    linarith only [ht,hps,pow_pos (show (0:ℝ) < 4 by norm_num) t]
  have hsub : flat (root N) (budget N a K) A :=
    fun q _ χ hq => hstock.left q χ (Focus.low hq P _)
  have hb₁ : budget N a K ≤ (A.card:ℝ)/L N^2 := by
    rw [le_div_iff₀ (by positivity)]
    have hv : volume N ≤ 8192*A.card := by
      apply le_of_mul_le_mul_right _ (sq_pos_of_pos hpos)
      rw [vol]
      linarith only [hstock.large]
    linarith only [hv,hb.2.2.2.2,mul_le_mul_of_nonneg_right hb.2.1 (sq_nonneg (L N)),
      mul_nonneg hb.1 (sq_nonneg (L N))]
  have hh : 2048*(4:ℝ)^t ≤ L N :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) ht)
      (by norm_num)).trans h₂
  have hroot : (32*L N)^2 ≤ root N := by linarith only [hsize]
  have hy := TagLift.adaptive hp hcard hl hh hroot hP hsub hb₁
  let u := fun n => boost t (avg N P n)
  have hw : ∀ n, u n ∈ Set.Icc (0:ℝ) 1 :=
    fun n => (bounds _ (TwistStats.avg_bounds _ _ n)).1
  have hm : P.card*MaskCapacity.base N ≤ 8589934592*mass A u :=
    (TagLift.mass_bound hpos (by linarith : 0 ≤ ell N) hmt hstock.large).trans
      (mul_le_mul_of_nonneg_left hy (by norm_num))
  obtain ⟨v,hv,hbase⟩ := RestrictedStock.base hstock
  have hbase' : Close (Focus.scope N P (0+2^t)) (2*budget N a K) A D
      (fun _ => 1) (fun _ => v) := by
    intro q _ χ hq
    exact hbase q χ (Focus.mono (by simpa using Focus.fits hc) hq)
  have hf := Focus.transfer hp hP t (by exact mul_nonneg (by norm_num) hb.1) hbase'
  simp only [mul_one] at hf
  have hg : close (root N) (allowance N a ε) A D u (fun n => u n*v) := by
    intro q _ χ hq
    exact (hf q χ (Focus.low hq P 0)).trans (hen t hc)
  have hsup (n : ℕ) (hx : 2*n ≤ N) (hz : u n ≠ 0) :
      ¬(N-n).Prime ∧ ∃ p ∈ P, p ∣ N-n := by
    obtain ⟨p,hp',hd⟩ := TagLift.hit_list (N:=N) (n:=n) (by omega) t hz
    have ht : 2*p < N := by
      have hlo : (p:ℝ) ≤ L N^2 := (hP p hp').2.2.2.trans (by nlinarith)
      exact_mod_cast (show 2*(p:ℝ) < N by linarith [hn.1])
    have hp₂ := (hP p hp').1.one_lt
    refine ⟨fun h => ?_,p,hp',hd⟩
    rcases (Nat.dvd_prime h).mp hd with hh|hh <;> omega
  have hil := le_mul_of_one_le_left (MaskCapacity.base_nonneg (by
    change 1 ≤ L N; linarith) : 0 ≤ MaskCapacity.base N)
      (by exact_mod_cast hp : (1:ℝ) ≤ P.card)
  have hge : 6*allowance N a ε ≤ mass A u := by linarith only [hm,hb.2.2.2.1,hil]
  obtain ⟨S,T,hS,hT,hd,hu'⟩ :=
    round_swap (by exact_mod_cast hn') (by linarith) hstock hA hD hw hv hsup hg hr hge
      hcost.1 hcost.2.2.2
  have hpl := place hP hd
  exact ⟨S,T,hS,hT,hpl.1,hpl.2.1,hpl.2.2,by linarith only [hm,hu']⟩

end
end FineList
