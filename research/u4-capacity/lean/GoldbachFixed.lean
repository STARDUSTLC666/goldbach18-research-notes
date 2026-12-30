import GoldbachMarked
import GoldbachZero

/-!
# A fixed-exponent capacity problem on fully restorable deletions

No zero assumption is used to obtain the alternative or its implications
for possible failures. The reverse direction of the equivalence with
asymptotic Goldbach is isolated as a conditional theorem.
-/

namespace FixedCapacity
open Finset Real Filter TwistLevels PairedBound PairedAsymptotic LoadAlternative
  SemiprimeReduction PsiWindow MarkedSwap ShortStock Restorable
  SwapAveraging CharacterTransfer
open scoped Classical
noncomputable section

def represented (N : ℕ) : Prop := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=N

def pureBox (N : ℕ) (D A : Finset ℕ) : Prop :=
  (∀ p ∈ D, primeBox N p ∧ marked N p) ∧ (∀ a ∈ A, productBox N a ∧ marked N a)

def limit20 (family : ℕ → Finset ℕ → Finset ℕ → Prop) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, Even N →
    ∀ D A : Finset ℕ, Shape N D A → Tests 20 N D A → family N D A →
      (D.card:ℝ) ≤ B*scale N

theorem represented_iff (N : ℕ) : represented N ↔ (representations N).Nonempty := by
  constructor
  · rintro ⟨p,q,hp,hq,he⟩
    have hlt : p < N := by have := hq.pos; omega
    exact ⟨p,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioo.mpr ⟨hp.one_lt,hlt⟩,hp⟩,
      by rwa [show N-p=q by omega]⟩⟩
  rintro ⟨p,hh⟩
  obtain ⟨hm,hq⟩ := mem_filter.mp hh
  obtain ⟨ha,hp⟩ := mem_filter.mp hm
  exact ⟨p,N-p,hp,hq,Nat.add_sub_of_le (mem_Ioo.mp ha).2.le⟩

theorem all_free {N : ℕ} {D A : Finset ℕ} (hs : Shape N D A) (hb : pureBox N D A) :
    free N D A = D := by
  ext p
  rw [free_iff]
  refine ⟨And.left,fun hp => ⟨hp,(hb.1 p hp).2.1,?_⟩⟩
  intro ha
  have hk := (hb.1 p hp).1.2
  have hw := (hb.2 _ ha).1.2.1
  have := (hs.1 p hp).2
  omega

theorem blocked {N : ℕ} {D A : Finset ℕ} (hs : Shape N D A) (hb : pureBox N D A) :
    ¬ represented N := by
  have hem : paired N D = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr (fun p h => ?_)
    obtain ⟨hd,hp⟩ := mem_filter.mp h
    exact (hb.1 p hd).2.1 hp
  have hk := pair_cover hs
  rw [hem,card_empty,mul_zero] at hk
  rw [represented_iff,← card_pos]
  exact not_lt.mpr hk

theorem forget_pairs {N : ℕ} {D A : Finset ℕ} (hne : ¬ represented N)
    (h : layout N D A) : pureBox N D A :=
  ⟨fun p hp => (h.2.1 p hp).resolve_left (fun hm =>
    hne ((represented_iff N).mpr ⟨p,hm⟩)),h.2.2⟩

theorem from_full (h : Published) (family : ℕ → Finset ℕ → Finset ℕ → Prop) :
    limit20 family := by
  obtain ⟨B,hB,hh⟩ := LoadAlternative.upper h 20
  refine ⟨B,hB,?_⟩
  filter_upwards [hh] with N hn
  intro he D A hs ht _
  exact le_of_not_gt fun hgt => hn he ⟨D,A,hs,by simpa using ht,hgt⟩

theorem alternative (a : ℕ) (B : ℝ) :
    ∀ᶠ N : ℕ in atTop, ((representations N).card:ℝ) ≤ err N (2*a+19) →
      Far N a ∨ oversized N (2*a+20) B := by
  filter_upwards [U4Zero.link,test_or_marked (a+2) B] with N hu hv
  rw [show 2*(a+2)+15 = 2*a+19 by omega,show 2*(a+2)+16 = 2*a+20 by omega] at hv
  intro hr
  rcases hv hr with hn|hs
  · exact Or.inl (by_contradiction fun hz => hn (hu a hz))
  exact Or.inr hs

theorem abundant20 (h : limit20 layout) :
    ∀ᶠ N : ℕ in atTop, Even N → ¬ Far N 0 →
      √N*(log N)^19 < ((representations N).card:ℝ) := by
  obtain ⟨B,_,hb⟩ := h
  filter_upwards [alternative 0 B,hb] with N ha hn
  intro he hz
  by_contra! hl
  obtain ⟨D,A,hs,ht,hf,hw⟩ := (ha hl).resolve_left hz
  exact hw.not_ge (hn he D A hs (by norm_num at ht; exact ht) hf)

theorem missing (B : ℝ) :
    ∀ᶠ N : ℕ in atTop, ¬ represented N →
      Far N 0 ∨ ∃ D A, Shape N D A ∧ Tests 20 N D A ∧ pureBox N D A ∧
        free N D A = D ∧ B*scale N < D.card := by
  filter_upwards [alternative 0 B,grow.eventually (eventually_ge_atTop 1)] with N ha hl
  intro hne
  have hem : representations N = ∅ :=
    not_nonempty_iff_eq_empty.mp (mt (represented_iff N).mpr hne)
  have hp : 0 < L N := by linarith
  have hd : ((representations N).card:ℝ) ≤ err N (2*0+19) := by
    rw [hem,card_empty,Nat.cast_zero]
    unfold err root
    positivity
  rcases ha hd with hz|⟨D,A,hs,ht,hf,hw⟩
  · exact Or.inl hz
  have hb := forget_pairs hne hf
  exact Or.inr ⟨D,A,hs,by norm_num at ht; exact ht,hb,all_free hs hb,hw⟩

theorem forces_zero (h : limit20 pureBox) :
    ∀ᶠ N : ℕ in atTop, Even N → ¬ represented N → Far N 0 := by
  obtain ⟨B,_,hb⟩ := h
  filter_upwards [missing B,hb] with N ha hn
  intro he hne
  refine (ha hne).resolve_right ?_
  rintro ⟨D,A,hs,ht,hf,_,hw⟩
  exact hw.not_ge (hn he D A hs ht hf)

theorem from_goldbach (hg : ∀ᶠ N : ℕ in atTop, Even N → represented N) :
    limit20 pureBox := by
  refine ⟨1,zero_lt_one,?_⟩
  filter_upwards [hg] with N hn
  intro he D A hs _ hf
  exact (blocked hs hf (hn he)).elim

theorem equivalent (hz : PrimitiveLine) :
    limit20 pureBox ↔
      ∀ᶠ N : ℕ in atTop, Even N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=N := by
  refine ⟨?_,from_goldbach⟩
  intro h
  filter_upwards [forces_zero h] with N hn
  exact fun he => by_contradiction (fun hm => excludes hz N 0 (hn he hm))

end
end FixedCapacity
