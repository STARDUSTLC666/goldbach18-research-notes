import GoldbachArcRows
import GoldbachArcFiber

/-!
# Dyadically dilated pairs for either side of every admissible swap
-/

namespace ArcCount
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open ArcRoots ArcLedger ArcRow ArcMatch OrbitCount OrbitDiscard OrbitSieve
  ProfileDivisors FreeSieve MaskCapacity
open MarkedUniform (levelZ)

theorem decompose {N m q : ℕ} (hm : 1 ≤ m) (he : 2 ∣ m)
    (hz : 2 ≤ levelZ N) {X U : Finset ℕ} (d : Bool) (hv : ∀ x ∈ X, x < N) (hu : ∀ x ∈ U, x < N)
    (hr : ∀ y ∈ U, rough N y) :
    ((pairs m q X U d).card:ℝ) ≤
      (∑ k ∈ steps q (m*N), ((row m X U d (offset false q k)).card:ℝ)) +
       ∑ k ∈ steps q (m*N), ((row m X U d (offset true q k)).card:ℝ) := by
  let F := fun s => (steps q (m*N)).biUnion fun k => row m X U d (offset s q k)
  have hi : pairs m q X U d ⊆ F false ∪ F true := by
    rintro ⟨x,y⟩ h
    obtain ⟨k,hk,ha|ha⟩ := ArcMatch.locate hm he hz hv hu hr h
    · exact mem_union_left _ (mem_biUnion.mpr ⟨k,hk,ha⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨k,hk,ha⟩)
  have hb (s : Bool) : (F s).card ≤
      ∑ k ∈ steps q (m*N), (row m X U d (offset s q k)).card := card_biUnion_le
  exact_mod_cast (card_le_card hi).trans ((card_union_le _ _).trans
    (Nat.add_le_add (hb false) (hb true)))

theorem sifted {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ X : Finset ℕ, (∀ x ∈ X, x < N) → (∀ x ∈ X, rough N x) →
      ∀ U : Finset ℕ, U ⊆ D ∨ U ⊆ A → (∀ x ∈ U, rough N x) →
      ∀ q : ℕ, 1 ≤ q → q ≤ N → ∀ m : ℕ, (∃ j : ℕ, m = 2^(j+1)) →
      m ≤ level N ^ 3 → m.Coprime q → ∀ d : Bool,
      (q.totient:ℝ) * (pairs m q X U d).card ≤ 4*kappa C * (N:ℝ) * base N := by
  filter_upwards [simultaneous hc,OrbitEuler.spare,FreeTarget.energy,ProfileSquares.asymptotics]
    with N h hn hz hl
  intro D A hs ht X hx hx' U hu hr q hq hq' m hp hm hmq d
  obtain ⟨j,rfl⟩ := hp
  have hpos : 1 ≤ 2^(j+1) := Nat.one_le_pow _ _ (by decide)
  have he : 2 ∣ 2^(j+1) := dvd_pow_self 2 (by omega)
  have hv : ∀ x ∈ U, x < N := by
    intro x hx
    rcases hu with hu|hu
    · exact (hs.1 x (hu hx)).2
    exact (hs.2.1 x (hu hx)).2.1
  obtain ⟨e,hw⟩ := h _ hpos hm D A hs ht U hu
  have hh := ArcRows.add hc hl.2.1 hn hpos ⟨j+1,rfl⟩ hq hq' hmq hx' hr hw d
  refine (mul_le_mul_of_nonneg_left (decompose (q:=q) hpos he hz.1 d hx hv hr)
    (Nat.cast_nonneg _)).trans ?_
  rw [mul_add]
  exact (add_le_add (hh false) (hh true)).trans_eq (by ring)

def constant (C : ℝ) := 4*kappa C + 16

theorem below {N : ℕ} {D A X : Finset ℕ} (hs : Shape N D A) (hX : X ⊆ D ∨ X ⊆ A) :
    ∀ x ∈ X, x < N := by
  intro x hx
  rcases hX with hX|hX
  · exact (hs.1 x (hX hx)).2
  exact (hs.2.1 x (hX hx)).2.1

theorem full {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ X : Finset ℕ, X ⊆ D ∨ X ⊆ A → ∀ U : Finset ℕ, U ⊆ D ∨ U ⊆ A →
      ∀ q : ℕ, 1 ≤ q → q ≤ N → Odd q → ∀ j : ℕ, 1 ≤ j → 2^j ≤ level N ^ 3 →
      ∀ d : Bool, (q.totient:ℝ) * (pairs (2^j) q X U d).card ≤
        constant C * (N:ℝ) * base N := by
  filter_upwards [sifted hc,OrbitDiscard.small hc] with N h hd
  intro D A hs ht X hx U hu q hq hq' ho j hj hm d
  let V := dust N X ∪ dust N U
  have hv : (V.card:ℝ) ≤ 4*base N := by
    have h₁ := Nat.cast_le (α:=ℝ) |>.mpr (card_union_le (dust N X) (dust N U))
    rw [Nat.cast_add] at h₁
    exact h₁.trans ((add_le_add (hd.2 D A hs ht X hx) (hd.2 D A hs ht U hu)).trans_eq (by ring))
  have hl := below hs hx
  have hr : ∀ x ∈ U \ V, rough N x := fun _ ha => clean (mem_sdiff.mp ha).1
    (fun hb => (mem_sdiff.mp ha).2 (mem_union_right _ hb))
  have hs' : ∀ x ∈ X \ V, rough N x := fun _ ha => clean (mem_sdiff.mp ha).1
    (fun hb => (mem_sdiff.mp ha).2 (mem_union_left _ hb))
  have hk : U \ V ⊆ D ∨ U \ V ⊆ A :=
    hu.imp (Subset.trans sdiff_subset) (Subset.trans sdiff_subset)
  have hp : (2^j).Coprime q := (Nat.coprime_two_left.mpr ho).pow_left j
  have ha := h D A hs ht _ (fun x hh => hl x (mem_sdiff.mp hh).1) hs' _ hk hr
    q hq hq' (2^j) ⟨j-1,by rw [Nat.sub_add_cancel hj]⟩ hm hp d
  refine (ArcFiber.exceptions d hl hq' hp.symm (below hs hu) V).trans ?_
  unfold constant
  linarith only [ha,mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) N)]

end
end ArcCount
