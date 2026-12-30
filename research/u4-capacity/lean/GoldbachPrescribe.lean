import GoldbachTune

/-!
# Swaps for every prescribed short list
-/

namespace TagBuild
open Filter Finset Real RoundApply RoundTests TwistMask TwistBoost TwistLevels TwistStats
  SwapAveraging PairedBound PairedAsymptotic CharacterTransfer SemiprimeReduction ResidueSwap
  ShortStock NarrowTest MarkedSwap TagCover TagLift
open scoped Classical
noncomputable section

theorem prescribe (c : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ P : Finset ℕ, band N (L N) P →
      0 < P.card → (P.card:ℝ) ≤ ell N^2 →
      ∀ (A D : Finset ℕ), Stock N c (ell N/8192) A D →
      (∀ a ∈ A, productBox N a) → (∀ p ∈ D, primeBox N p) →
      ((representations N).card:ℝ) ≤ err N (c+10) →
      ∃ U V, Shape N U V ∧ Tests ((c+11:ℕ):ℝ) N U V ∧ layout N U V ∧
        covers N P (U \ representations N) ∧ covers N P V ∧
        P.card * MaskCapacity.base N ≤ 17179869184*U.card := by
  filter_upwards [TwistLevels.levels,TwistStock.estimates c,power 2 1024,baseline c,
    grow₂.eventually (eventually_ge_atTop 8192)] with N ht he hq₀ hfloor hell
  intro P hP hp hps A D h hbox hprime hr
  obtain ⟨r,h₁,h₂,h₃,h₄,h₅⟩ := ht
  obtain ⟨t,ht,hmt,hcard⟩ := tune hps r h₁
  have hk : 1 ≤ ell N/8192 := by linarith
  obtain ⟨hl,hn,hll,hbig,hma,her,herr,he₁,he₂⟩ := he
  have hpos : 0 < L N := by linarith
  have hroot : 0 ≤ root N := Real.sqrt_nonneg _
  have hE : 0 ≤ err N c := by unfold err; positivity
  have htt := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) ht
  have hext := pow_le_pow_right₀ (by norm_num : (1:ℕ) ≤ 2) ht
  have hwidth := (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith : 1 ≤ 32*L N) hext) hroot).trans h₄
  have hcost : TwistBoost.cost t ≤ L N^7 :=
    (div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 8) hext)
      (by norm_num : (0:ℝ) ≤ 8)).trans h₅
  have hsmall : err N c ≤ (A.card:ℝ)/L N^2 := by
    rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ (by positivity : 0 < L N^2)
    linarith only [he₁,h.large,le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) N) hk]
  let u := fun n => boost t (avg N P n)
  have hu : ∀ n, u n ∈ Set.Icc (0:ℝ) 1 := fun n => (bounds _ (TwistStats.avg_bounds _ _ n)).1
  have hlow : root N ≤ EdgeLevel.limit N := le_mul_of_one_le_right hroot
    (Real.one_le_exp (by positivity))
  have hsub : (32*L N)^2 ≤ bound N := le_min hbig ((by linarith only [hq₀] : (32*L N)^2 ≤ root N).trans hlow)
  have hy := adaptive hp hcard hl (show 2048*(4:ℝ)^t ≤ L N by linarith only [htt,h₂])
    hsub hP h.left hsmall
  have hm : P.card*MaskCapacity.base N ≤ 8589934592*mass A u :=
    (mass_bound hpos (by linarith : 0 ≤ ell N) hmt h.large).trans
      (mul_le_mul_of_nonneg_left hy (by norm_num))
  obtain ⟨v,hv,hb⟩ := NarrowTest.base h
  have hb' : close (root N * (32*L N)^(2^t:ℕ)) (2*err N c) A D (fun _ => 1) (fun _ => v) :=
    fun q _ χ hq => hb q χ (hq.trans (le_min hwidth (EdgeLevel.contains (by linarith) (by nlinarith) (htt.trans h₃) hll)))
  have hx (p : ℕ) (h : p ∈ P) : 1 ≤ p ∧ N.Coprime p ∧ (p:ℝ) ≤ 32*L N :=
    ⟨(hP p h).1.pos,(hP p h).2.1,(hP p h).2.2.2⟩
  have hf := transfer hp (by linarith : 1 ≤ 32*L N) hx t (by positivity) hb'
  simp only [mul_one] at hf
  have hg : close (Real.sqrt N) (err N (c+10)) A D u (fun n => u n*v) := by
    intro q _ χ hq
    exact (hf q χ hq).trans (by linarith only [her,mul_le_mul_of_nonneg_right hcost hE])
  have hsafe (a : ℕ) (ha : a ∈ A) (h₀ : u a ≠ 0) : RoundRepair.safe N a := by
    obtain ⟨hm₁,hm₂,hm₃⟩ := h.products a ha
    have hd : 32*L N < ((N-a:ℕ):ℝ) := by
      have hh : 2*(a:ℝ) < N := by exact_mod_cast hm₂
      rw [Nat.cast_sub (by omega : a ≤ N)]
      nlinarith
    exact ⟨hm₁,hm₂,hm₃,TwistStats.avg_safe hP (by omega) hd t h₀⟩
  have hv' (n : ℕ) : u n*v ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (hu n).1 hv.1,(mul_le_of_le_one_right (hu n).1 hv.2).trans (hu n).2⟩
  have ha : A ⊆ range N := fun a ha => mem_range.mpr (by have := (h.products a ha).2.1; omega)
  have hil := le_mul_of_one_le_left (MaskCapacity.base_nonneg (by
    change 1 ≤ L N; linarith) : 0 ≤ MaskCapacity.base N)
      (by exact_mod_cast hp : (1:ℝ) ≤ P.card)
  have hge : 6*err N (c+10) ≤ mass A u := by linarith only [hm,hfloor,hil]
  obtain ⟨U,V,hs,hU,hR,hV,hy',hh⟩ := SupportRound.supported hn (by exact (show 2 ≤ L N by linarith))
    ha h.primes hu hv' hsafe hma hr hge hg
  have hloc : layout N U V := by
    refine ⟨hR,?_,?_⟩
    · intro n hn
      rcases mem_union.mp (hU hn) with hu'|hr'
      · obtain ⟨hd,hw⟩ := mem_filter.mp hu'
        have hg' := hprime n hd
        exact Or.inr ⟨hg',mark hP hl hbig hg'.2 t (left_ne_zero_of_mul hw)⟩
      exact Or.inl hr'
    · intro n hn
      obtain ⟨ha',hw⟩ := mem_filter.mp (hV hn)
      exact ⟨hbox n ha',mark hP hl hbig (h.products n ha').2.1.le t hw⟩
  have hd' : covers N P (U \ representations N) := by
    intro n hn
    obtain ⟨hm',hr'⟩ := mem_sdiff.mp hn
    have hm₀ := (mem_union.mp (hU hm')).resolve_right hr'
    exact hit_list (hs.1 _ hm').2 t (left_ne_zero_of_mul (mem_filter.mp hm₀).2)
  have ha' : covers N P V := fun n hn =>
    hit_list (hs.2.1 n hn).2.1 t (mem_filter.mp (hV hn)).2
  refine ⟨U,V,hs,?_,hloc,hd',ha',by linarith only [hm,hy']⟩
  intro q _ χ hq
  rw [tolerance,Real.rpow_natCast]
  exact (hh q χ hq).trans herr

def achieved (N c : ℕ) (P : Finset ℕ) : Prop :=
  ∃ D A, Shape N D A ∧ Tests (c:ℝ) N D A ∧ layout N D A ∧
    covers N P (D \ representations N) ∧ covers N P A ∧
    P.card * MaskCapacity.base N ≤ 17179869184*D.card

theorem assemble (d : ℕ) :
    ∀ᶠ N : ℕ in atTop, NarrowTest.Control N d →
      ((representations N).card:ℝ) ≤ err N (2*d+15) →
      ∀ P : Finset ℕ, band N (L N) P → 0 < P.card → (P.card:ℝ) ≤ ell N^2 →
        achieved N (2*d+16) P := by
  filter_upwards [prescribe (2*d+5),ManyLayers.supply d] with N hb hs
  intro hc hr P hP hp hup
  obtain ⟨A,D,h,ha,hd⟩ := hs hc
  exact hb P hP hp hup A D h ha hd hr

end
end TagBuild
