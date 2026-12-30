import GoldbachSupport
import GoldbachFrame

/-!
# Simultaneous localization of deletions and insertions

Both supports (apart from primes in a representation) have complements
hit by small primes from the same interval. The prime can depend on the element.
-/

namespace MarkedSwap
open Filter Finset Real RoundApply RoundTests TwistMask TwistBoost TwistLevels TwistStats
  SwapAveraging PairedBound PairedAsymptotic CharacterTransfer SemiprimeReduction ResidueSwap
  ShortStock NarrowTest
open scoped Classical
noncomputable section

def marked (N n : ℕ) : Prop :=
  ¬(N-n).Prime ∧ ∃ p : ℕ, p.Prime ∧ N.Coprime p ∧ L N < p ∧ (p:ℝ) ≤ 32*L N ∧ p ∣ N-n

def layout (N : ℕ) (D A : Finset ℕ) : Prop :=
  representations N ⊆ D ∧
  (∀ d ∈ D, d ∈ representations N ∨ primeBox N d ∧ marked N d) ∧
  (∀ a ∈ A, productBox N a ∧ marked N a)

theorem mark {N n : ℕ} {P : Finset ℕ} (hP : band N (L N) P)
    (hl : 64 ≤ L N) (hb : (32*L N)^2 ≤ (N:ℝ))
    (hn : 2*n ≤ N) (t : ℕ) (h : boost t (avg N P n) ≠ 0) : marked N n := by
  have hv : 2*(n:ℝ) ≤ N := by exact_mod_cast hn
  have hN : 64*L N < (N:ℝ) := by nlinarith
  have hh : n < N := by exact_mod_cast (show (n:ℝ) < N by linarith)
  have hx : 32*L N < ((N-n:ℕ):ℝ) := by rw [Nat.cast_sub hh.le]; linarith
  refine ⟨avg_safe hP hh hx t h,?_⟩
  by_contra hnone
  apply h
  have hz (p : ℕ) (hp : p ∈ P) : hit N p n = 0 := by
    unfold hit
    simp only [ZMod.natCast_eq_natCast_iff]
    refine ite_eq_right (fun hd => ?_)
    obtain ⟨ha,hb',hu,hw⟩ := hP p hp
    exact hnone ⟨p,ha,hb',hu,hw,(Nat.modEq_iff_dvd' hh.le).mp hd.symm⟩
  rw [avg,sum_eq_zero hz,zero_div,TwistBoost.zero]

theorem build_marked (c : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ (k : ℝ), 1 ≤ k → ∀ (A D : Finset ℕ), Stock N c k A D →
      (∀ a ∈ A, productBox N a) → (∀ p ∈ D, primeBox N p) →
      ((representations N).card:ℝ) ≤ err N (c+10) →
      ∃ U V, Shape N U V ∧ Tests ((c+11:ℕ):ℝ) N U V ∧ layout N U V ∧ k*scale N ≤ 1024*U.card := by
  filter_upwards [many,levels,TwistStock.estimates c,power 2 1024] with N hP ht he hq₀
  intro k hk A D h hbox hprime hr
  obtain ⟨P,hP,hps⟩ := hP
  obtain ⟨t,h₁,h₂,h₃,h₄,h₅⟩ := ht
  obtain ⟨hl,hn,hll,hbig,hma,her,herr,he₁,he₂⟩ := he
  have hpos : 0 < L N := by linarith
  have hroot : 0 ≤ root N := Real.sqrt_nonneg _
  have hE : 0 ≤ err N c := by unfold err; positivity
  have hcard : 2048*(4:ℝ)^t ≤ P.card := by linarith
  have hp : 0 < P.card := by
    exact_mod_cast (show (0:ℝ) < P.card from lt_of_lt_of_le (by positivity) hcard)
  have hsmall : err N c ≤ (A.card:ℝ)/L N^2 := by
    rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ (by positivity : 0 < L N^2)
    linarith only [he₁,h.large,le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) N) hk]
  let u := fun n => boost t (avg N P n)
  have hu : ∀ n, u n ∈ Set.Icc (0:ℝ) 1 := fun n => (bounds _ (TwistStats.avg_bounds _ _ n)).1
  have hlow : root N ≤ EdgeLevel.limit N := le_mul_of_one_le_right hroot
    (Real.one_le_exp (by positivity))
  have hsub : (32*L N)^2 ≤ bound N := le_min hbig ((by linarith only [hq₀] : (32*L N)^2 ≤ root N).trans hlow)
  have hy := lower hcard h₂ hsub hP h.left hsmall
  have hm : k*scale N ≤ 512*mass A u :=
    (TwistStock.min_mass hpos (zero_le_one.trans hk) h.large h₁).trans
      (mul_le_mul_of_nonneg_left hy (by norm_num))
  obtain ⟨v,hv,hb⟩ := base h
  have hb' : close (root N * (32*L N)^(2^t:ℕ)) (2*err N c) A D (fun _ => 1) (fun _ => v) :=
    fun q _ χ hq => hb q χ (hq.trans (le_min h₄ (EdgeLevel.contains (by linarith) (by nlinarith) h₃ hll)))
  have hx (p : ℕ) (h : p ∈ P) : 1 ≤ p ∧ N.Coprime p ∧ (p:ℝ) ≤ 32*L N :=
    ⟨(hP p h).1.pos,(hP p h).2.1,(hP p h).2.2.2⟩
  have hf := transfer hp (by linarith : 1 ≤ 32*L N) hx t (by positivity) hb'
  simp only [mul_one] at hf
  have hg : close (Real.sqrt N) (err N (c+10)) A D u (fun n => u n*v) := by
    intro q _ χ hq
    exact (hf q χ hq).trans (by linarith only [her,mul_le_mul_of_nonneg_right h₅ hE])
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
  have hil := le_mul_of_one_le_left (by unfold scale; positivity : 0 ≤ scale N) hk
  have hge : 6*err N (c+10) ≤ mass A u := by linarith only [hm,he₂,hil]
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
  refine ⟨U,V,hs,?_,hloc,by linarith only [hm,hy']⟩
  intro q _ χ hq
  rw [tolerance,Real.rpow_natCast]
  exact (hh q χ hq).trans herr

def oversized (N c : ℕ) (B : ℝ) : Prop :=
  ∃ D A, Shape N D A ∧ Tests (c:ℝ) N D A ∧ layout N D A ∧ B*scale N < D.card

theorem test_or_marked (d : ℕ) (B : ℝ) :
    ∀ᶠ N : ℕ in atTop, ((representations N).card:ℝ) ≤ err N (2*d+15) →
      ¬ Control N d ∨ oversized N (2*d+16) B := by
  let k := 1024*|B|+1
  have hk : 1 ≤ k := by unfold k; linarith [abs_nonneg B]
  filter_upwards [supply_in_box d k,build_marked (2*d+5),grow.eventually (eventually_gt_atTop 0),
    grow₂.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0] with N h hb hl he hn
  intro hr
  by_cases hc : Control N d
  · obtain ⟨A,D,hs,ha,hd⟩ := h hc
    obtain ⟨U,V,hu,hv,hloc,hw⟩ := hb k hk A D hs ha hd hr
    refine Or.inr ⟨U,V,hu,hv,hloc,?_⟩
    have hpos : 0 < scale N := by
      change 0 < (N:ℝ)*ell N^2/L N^3
      positivity
    unfold k at hw
    linarith only [hw,hpos,mul_le_mul_of_nonneg_right (le_abs_self B) hpos.le]
  exact Or.inl hc

end
end MarkedSwap
