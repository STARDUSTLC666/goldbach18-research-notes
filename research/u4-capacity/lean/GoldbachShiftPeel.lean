import GoldbachShiftFinal

/-!
# Deletion orders and square neighbours in either direction
-/

namespace ShiftPeel
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open ShiftIndependent ShiftAxis ShiftDecay ShiftLinks ShiftCode ShiftAnchor ShiftSlice FanBudget FanScreen TileBlock TilePartition TileSupply TileSize RootLengths RootPacking MaskCapacity

abbrev Tails := ℕ → Finset ℕ

def ordered (H : Tails) (W : Finset ℕ) :=
  ∀ V ⊆ W, V.Nonempty → ∃ x ∈ V, V ⊆ H x

theorem schedule (P : ℕ → Finset ℕ → Prop) (W : Finset ℕ)
    (h : ∀ V ⊆ W, V.Nonempty → ∃ x ∈ V, P x V) :
    ∃ H : Tails, ordered H W ∧ ∀ x ∈ W, P x (H x) := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    rcases W.eq_empty_or_nonempty with hw|hw
    · subst W
      refine ⟨fun _ => ∅,fun V hv he => ?_,by simp⟩
      exact (he.ne_empty (subset_empty.mp hv)).elim
    obtain ⟨x,hx,hp⟩ := h W (Subset.refl _) hw
    obtain ⟨H,ho,hh⟩ := ih _ (erase_ssubset hx)
      (fun V hv => h V (hv.trans (erase_subset _ _)))
    refine ⟨fun y => if y = x then W else H y,?_,?_⟩
    · intro V hv he
      by_cases hm : x ∈ V
      · exact ⟨x,hm,by simpa using hv⟩
      have hv' : V ⊆ W.erase x := fun y hy =>
        mem_erase.mpr ⟨fun ht => hm (ht ▸ hy),hv hy⟩
      obtain ⟨y,hy,ht⟩ := ho V hv' he
      exact ⟨y,hy,by simpa only [ite_eq_right (mem_erase.mp (hv' hy)).1] using ht⟩
    intro y hy
    dsimp only
    split
    · subst y
      exact hp
    · exact hh y (mem_erase.mpr ⟨by assumption,hy⟩)

def adjacent (a b : ℕ) := ∃ m : ℕ, 1 ≤ m ∧ (a + m^2 = b ∨ b + m^2 = a)
def around (f g : ℕ → ℕ) (V : Finset ℕ) (x : ℕ) :=
  V.filter fun y => f y = f x ∧ adjacent (g x) (g y)
def thin (f g : ℕ → ℕ) (k : ℕ) (H : Tails) (x : ℕ) :=
  (around f g (H x) x).card < k

variable {H : Tails} {W : Finset ℕ} {f g : ℕ → ℕ} {k n : ℕ}

theorem choose_line (ho : ordered H W) (ht : ∀ x ∈ W, thin f g k H x)
    (i : ℕ) (V : Finset ℕ) (hv : V ⊆ W) (hi : ∀ x ∈ V, f x = i) :
    ∃ S ⊆ V, free (S.image g) ∧ V.card ≤ k * S.card := by
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    rcases V.eq_empty_or_nonempty with h|h
    · subst V
      exact ⟨∅,Subset.rfl,by simp [free],by simp⟩
    obtain ⟨x,hx,hh⟩ := ho V hv h
    let J := insert x (around f g (H x) x)
    have hj : x ∈ J := mem_insert_self _ _
    have hs : V \ J ⊂ V := ⟨sdiff_subset,fun he => (mem_sdiff.mp (he hx)).2 hj⟩
    obtain ⟨S,hS,hf,hk⟩ := ih _ hs (hs.1.trans hv) (fun y hy => hi _ (hs.1 hy))
    have hm (a : ℕ) (ha : a ∈ S) : a ∈ V ∧ a ∉ J := mem_sdiff.mp (hS ha)
    have hn : x ∉ S := fun he => (hm x he).2 hj
    have hn' (y : ℕ) (hy : y ∈ S) : ¬adjacent (g x) (g y) := by
      obtain ⟨hy',hy''⟩ := hm y hy
      exact fun ha => hy'' (mem_insert_of_mem
        (mem_filter.mpr ⟨hh hy',(hi _ hy').trans (hi _ hx).symm,ha⟩))
    refine ⟨insert x S,insert_subset hx (hS.trans sdiff_subset),?_,?_⟩
    · intro a ha b hb m hp he
      rw [image_insert] at ha hb
      rcases mem_insert.mp ha with ha|ha <;> rcases mem_insert.mp hb with hb|hb
      · have hpos : 0 < m^2 := by positivity
        omega
      · obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
        exact hn' y hy ⟨m,hp,Or.inl (by rw [← ha,he])⟩
      · obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
        exact hn' y hy ⟨m,hp,Or.inr (by rw [← hb,he])⟩
      exact hf _ ha _ hb m hp he
    · have hh' : J.card ≤ k := (card_insert_le _ _).trans (ht _ (hv hx))
      have hc := card_le_card_sdiff_add_card (s:=V) (t:=J)
      rw [card_insert_of_notMem hn,mul_add,mul_one]
      omega

theorem narrow {B c : ℝ} (h : coords f g W n)
    (hp : ∀ S : Finset ℕ, S ⊆ range n → free S → (S.card:ℝ) ≤ B*(n:ℝ)^(1-c))
    (ho : ordered H W) (k : ℕ) :
    ((W.filter (thin f g k H)).card:ℝ) ≤ n * (k * (B*(n:ℝ)^(1-c))) := by
  let V := W.filter (thin f g k H)
  have hv : V ⊆ W := filter_subset _ _
  have ht : ordered H V := fun T hs => ho T (hs.trans hv)
  have hs (i : ℕ) (_ : i ∈ range n) :
      ((V.filter fun x => f x = i).card:ℝ) ≤ k * (B*(n:ℝ)^(1-c)) := by
    obtain ⟨S,hS,hf,hh⟩ := choose_line ht (k:=k) (g:=g) (fun _ hx => (mem_filter.mp hx).2)
      i _ (filter_subset _ _) (fun _ hx => (mem_filter.mp hx).2)
    have hw : S ⊆ W := hS.trans ((filter_subset _ _).trans hv)
    have hi : (S.image g).card = S.card := by
      apply card_image_of_injOn
      intro x hx y hy he
      exact (h x (hw hx)).1.symm.trans ((congrArg₂ (· * ·)
        ((mem_filter.mp (hS hx)).2.trans (mem_filter.mp (hS hy)).2.symm) he).trans (h y (hw hy)).1)
    have hn : S.image g ⊆ range n := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact (h x (hw hx)).2.2
    have hh' := Nat.cast_le (α:=ℝ) |>.mpr hh
    rw [Nat.cast_mul,← hi] at hh'
    exact hh'.trans (mul_le_mul_of_nonneg_left (hp _ hn hf) (Nat.cast_nonneg _))
  have hm := sum_le_sum hs
  rw [← Nat.cast_sum,sum_card_fiberwise_eq_card_filter,
    filter_true_of_mem (fun x hx => (h x (hv hx)).2.1),sum_const,card_range,nsmul_eq_mul] at hm
  exact hm

end
end ShiftPeel
