import GoldbachPrescribe
import GoldbachFixed

/-!
# The log-log threshold for prescribed lists

For missing targets the local zero alternative is unconditional.
The characterization for unrestricted targets uses the primitive zero-line
hypothesis only in the necessity direction.
-/

namespace ListThreshold
open Filter Finset Real TwistLevels TwistStats PairedBound PairedAsymptotic
  SwapAveraging CharacterTransfer TagBuild TagCover MaskCapacity TagBound
  FixedCapacity PsiWindow MarkedSwap
open scoped Classical
noncomputable section

def both (N : ℕ) (P D A : Finset ℕ) : Prop :=
  pureBox N D A ∧ covers N P D ∧ covers N P A

def witness (N : ℕ) (P : Finset ℕ) : Prop :=
  ∃ D A, Shape N D A ∧ Tests 20 N D A ∧ both N P D A ∧
    (P.card:ℝ)*base N ≤ 17179869184*D.card ∧
    (D.card:ℝ) ≤ P.card*(priceTag 20*base N)

theorem alternative (a : ℕ) :
    ∀ᶠ N : ℕ in atTop, ((representations N).card:ℝ) ≤ err N (2*a+19) →
      Far N a ∨ ∀ P : Finset ℕ, band N (L N) P → 0 < P.card →
        (P.card:ℝ) ≤ ell N^2 → achieved N (2*a+20) P := by
  filter_upwards [U4Zero.link,assemble (a+2)] with N h hz
  rw [show 2*(a+2)+15 = 2*a+19 by omega,show 2*(a+2)+16 = 2*a+20 by omega] at hz
  intro hr
  exact or_iff_not_imp_left.mpr fun hf => hz (h a hf) hr

theorem threshold :
    ∀ᶠ N : ℕ in atTop, Even N → ¬ represented N →
      Far N 0 ∨ ∀ P : Finset ℕ, band N (L N) P → 0 < P.card →
        (P.card:ℝ) ≤ ell N^2 → witness N P := by
  filter_upwards [alternative 0,one_side (by norm_num : (0:ℝ) ≤ 20),
    grow.eventually (eventually_ge_atTop 1)] with N ha hu hl
  intro he hne
  have hem : representations N = ∅ :=
    not_nonempty_iff_eq_empty.mp (mt (represented_iff N).mpr hne)
  have hp : 0 < L N := by linarith
  have hd : ((representations N).card:ℝ) ≤ err N (2*0+19) := by
    rw [hem,card_empty,Nat.cast_zero]
    unfold err root
    positivity
  rcases ha hd with hz|hw
  · exact Or.inl hz
  refine Or.inr ?_
  intro P hb h₀ ht
  obtain ⟨D,A,hs,hT,hf,hD,hA,hm⟩ := hw P hb h₀ ht
  rw [hem,sdiff_empty] at hD
  norm_num at hT
  exact ⟨D,A,hs,hT,⟨forget_pairs hne hf,hD,hA⟩,hm,hu he P hb D A hs hT (Or.inr hA)⟩

theorem enlarge {N : ℕ} {P Q D A : Finset ℕ} (h : P ⊆ Q) (hb : both N P D A) :
    both N Q D A := by
  refine ⟨hb.1,?_,?_⟩
  · intro n hn
    obtain ⟨p,hp,hd⟩ := hb.2.1 n hn
    exact ⟨p,h hp,hd⟩
  intro n hn
  obtain ⟨p,hp,hd⟩ := hb.2.2 n hn
  exact ⟨p,h hp,hd⟩

theorem portion {N : ℕ} {P : Finset ℕ} {B : ℝ} (hb : 0 < B) (he : 1 ≤ ell N)
    (hl : 17179869184*B + 1 ≤ ell N)
    (hp : (17179869184*B + 1)*ell N < P.card) :
    ∃ Q ⊆ P, 0 < Q.card ∧ (Q.card:ℝ) ≤ ell N^2 ∧
      17179869184*B*ell N < Q.card := by
  let k := ⌊(17179869184*B + 1)*ell N⌋₊
  have hpos : 0 ≤ (17179869184*B + 1)*ell N :=
    mul_nonneg (by positivity) (by linarith)
  have hk : (k:ℝ) ≤ (17179869184*B + 1)*ell N := Nat.floor_le hpos
  have hgt : 17179869184*B*ell N < (k:ℝ) := by
    have h : (17179869184*B + 1)*ell N < (k:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  obtain ⟨Q,hQ,heq⟩ := exists_subset_card_eq (Nat.cast_le (α:=ℝ) |>.mp (hk.trans hp.le))
  refine ⟨Q,hQ,?_⟩
  rw [heq]
  refine ⟨?_,hk.trans ?_,hgt⟩
  · exact_mod_cast (lt_trans (mul_pos (by positivity) (zero_lt_one.trans_le he)) hgt)
  rw [sq]
  exact mul_le_mul_of_nonneg_right hl (by linarith)

theorem overflow (B : ℝ) (hb : 0 < B) :
    ∀ᶠ N : ℕ in atTop, Even N → ¬ represented N → ¬ Far N 0 →
      ∀ P : Finset ℕ, band N (L N) P → (17179869184*B + 1)*ell N < P.card →
      ∃ D A, Shape N D A ∧ Tests 20 N D A ∧ both N P D A ∧ B*scale N < D.card := by
  filter_upwards [threshold,grow₂.eventually (eventually_ge_atTop (17179869184*B+1)),
    grow.eventually (eventually_ge_atTop 1),eventually_gt_atTop 0] with N hw hl hL hn
  intro he hm hz P hP hp
  have hll : 1 ≤ ell N := by linarith
  obtain ⟨Q,hQ,hq,hu,hgt⟩ := portion hb hll hl hp
  obtain ⟨D,A,hs,ht,hf,hb',_⟩ := (hw he hm).resolve_left hz Q
    (fun p h => hP p (hQ h)) hq hu
  refine ⟨D,A,hs,ht,enlarge hQ hf,?_⟩
  have hpos : 0 < base N := by
    change 0 < (N:ℝ)*ell N/L N^3
    have hx : 0 < ell N := by linarith
    have hy : 0 < L N := by linarith
    positivity
  rw [← base_scale]
  change B*(ell N*base N) < (D.card:ℝ)
  linarith only [hb',mul_lt_mul_of_pos_right hgt hpos]

def family (P : ℕ → Finset ℕ) (N : ℕ) := both N (P N)

def thin (P : ℕ → Finset ℕ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, Even N → ¬ represented N → ((P N).card:ℝ) ≤ K*ell N

def legal (P : ℕ → Finset ℕ) : Prop := ∀ᶠ N : ℕ in atTop, band N (L N) (P N)

theorem sufficient {P : ℕ → Finset ℕ} (hp : legal P) (hk : thin P) :
    limit20 (family P) := by
  obtain ⟨K,hK,h⟩ := hk
  have hc : (0:ℝ) ≤ 20 := by norm_num
  refine ⟨K*priceTag 20,mul_pos hK (positive hc),?_⟩
  filter_upwards [sharp hc,hp,h] with N hh hP ht
  intro he D A hs ha hf
  exact hh he (P N) hP K (ht he (blocked hs hf.1)) D A hs ha (Or.inr hf.2.2)

theorem local_limit {P : ℕ → Finset ℕ} (hp : legal P) (h : limit20 (family P)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, Even N → ¬ represented N →
      ¬ Far N 0 → ((P N).card:ℝ) ≤ K*ell N := by
  obtain ⟨B,hB,hb⟩ := h
  refine ⟨17179869184*B+1,by positivity,?_⟩
  filter_upwards [overflow B hB,hp,hb] with N hh hP hu
  intro he hm hz
  by_contra! hgt
  obtain ⟨D,A,hs,ht,hf,hw⟩ := hh he hm hz (P N) hP hgt
  exact hw.not_ge (hu he D A hs ht hf)

theorem exact_threshold {P : ℕ → Finset ℕ} (hp : legal P) (hz : PrimitiveLine) :
    limit20 (family P) ↔ thin P := by
  refine ⟨?_,sufficient hp⟩
  intro h
  obtain ⟨K,hK,hh⟩ := local_limit hp h
  refine ⟨K,hK,?_⟩
  filter_upwards [hh] with N hn
  exact fun he hm => hn he hm (excludes hz N 0)

theorem above {P : ℕ → Finset ℕ} (hp : legal P)
    (hg : ∀ K : ℝ, 0 < K → ∀ᶠ N : ℕ in atTop, K*ell N < (P N).card)
    (hz : PrimitiveLine) :
    limit20 (family P) ↔
      ∀ᶠ N : ℕ in atTop, Even N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=N := by
  rw [exact_threshold hp hz]
  constructor
  · rintro ⟨K,hK,h⟩
    filter_upwards [h,hg K hK] with N hn hN
    exact fun he => by_contradiction (fun hm => hN.not_ge (hn he hm))
  intro h
  refine ⟨1,zero_lt_one,?_⟩
  filter_upwards [h] with N hn
  exact fun he hm => (hm (hn he)).elim

end
end ListThreshold
