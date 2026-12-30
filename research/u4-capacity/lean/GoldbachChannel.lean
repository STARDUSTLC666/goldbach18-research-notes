import GoldbachAccuracy

/-!
# Transfer along one residue class and retain support during rounding
-/

namespace LocalWeight
open Finset Filter Real TwistLevels TwistMask RoundApply RoundTests LocalStrip
  RestrictedStock NarrowLayers FineScale PairedBound CharacterTransfer ResidueSwap
  SwapAveraging SemiprimeReduction ShortStock
open scoped Classical
noncomputable section

theorem single {N m : ℕ} [NeZero m] (hc : N.Coprime m)
    {U : ℕ → Prop} {E : ℝ} {A D : Finset ℕ} {w v : ℕ → ℝ}
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hle : U (m*q))
    (ht : Close U E A D w v) :
    ‖weighted χ A (fun n => hit N m n * w n) -
      weighted χ D (fun n => hit N m n * v n)‖ ≤ E := by
  have hh := compare (N:=N) (fun ψ : DirichletCharacter ℂ m =>
    weighted (twist ψ χ) A w - weighted (twist ψ χ) D v) (fun ψ => ht _ (twist ψ χ) hle)
  simp_rw [mul_sub] at hh
  rw [sum_sub_distrib,restrict hc,restrict hc,← mul_sub,norm_mul,Complex.norm_natCast] at hh
  exact le_of_mul_le_mul_left hh (by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos m))

theorem count {N m : ℕ} [NeZero m] (hc : N.Coprime m) {U : ℕ → Prop} {E : ℝ} {A : Finset ℕ}
    (h : Flat U E A) (hle : U m) :
    |mass A (hit N m) - (A.card:ℝ) / m.totient| ≤ E := by
  have hh := compare (N:=N) (fun ψ : DirichletCharacter ℂ m =>
    test ψ A - (if ψ = 1 then (A.card:ℂ) else 0)) (fun ψ => h m ψ hle)
  simp_rw [mul_sub] at hh
  have h₁ : (∑ ψ : DirichletCharacter ℂ m, ψ (N : ZMod m)⁻¹ * test ψ A) =
      (m.totient:ℂ)*(mass A (hit N m):ℂ) := by
    unfold test mass
    simp_rw [mul_sum]
    rw [sum_comm,Complex.ofReal_sum,mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ ((ZMod.isUnit_iff_coprime N m).mpr hc),hit]
    split <;> simp
  rw [sum_sub_distrib,h₁] at hh
  have hi : IsUnit (N : ZMod m)⁻¹ := by
    have hh : IsUnit (((N:ℤ) : ZMod m)) := by simpa using ((ZMod.isUnit_iff_coprime N m).mpr hc)
    simpa using ZMod.isUnit_inv hh
  simp only [mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true,MulChar.one_apply hi,one_mul] at hh
  have he : 0 < (m.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos m)
  have hv : (m.totient:ℂ)*(mass A (hit N m):ℂ) - A.card =
      (((m.totient:ℝ) * (mass A (hit N m) - (A.card:ℝ)/m.totient):ℝ):ℂ) := by
    rw [mul_sub,mul_div_cancel₀ _ he.ne']
    push_cast
    rfl
  rw [hv,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos he] at hh
  exact le_of_mul_le_mul_left hh he


def placed (N : ℕ) (g : ℕ → Prop) (D A : Finset ℕ) : Prop :=
  representations N ⊆ D ∧
  (∀ n ∈ D, n ∈ representations N ∨ primeBox N n ∧ ¬(N-n).Prime ∧ g n) ∧
  (∀ n ∈ A, productBox N n ∧ ¬(N-n).Prime ∧ g n)

theorem round_swap {N a : ℕ} {ε E : ℝ} {U : ℕ → Prop} {A D : Finset ℕ}
    {g : ℕ → Prop} {u : ℕ → ℝ} {v : ℝ}
    (hn : 1 ≤ (N:ℝ)) (hl : 2 ≤ L N)
    (h : Supply N U E A D) (ha' : ∀ n ∈ A, productBox N n)
    (hd' : ∀ n ∈ D, primeBox N n)
    (hu : ∀ n, u n ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1)
    (hsupp : ∀ n : ℕ, 2*n ≤ N → u n ≠ 0 → ¬(N-n).Prime ∧ g n)
    (hclose : close (root N) (allowance N a ε) A D u (fun n => u n*v))
    (hr : ((representations N).card:ℝ) ≤ allowance N a ε)
    (hm : 6*allowance N a ε ≤ mass A u)
    (he : margin N ≤ allowance N a ε)
    (ht : 21*allowance N a ε ≤ tolerance (index a ε) N) :
    ∃ S T, Shape N S T ∧ Tests (index a ε) N S T ∧ placed N g S T ∧
      mass A u / 2 ≤ (S.card:ℝ) := by
  have hv' (n : ℕ) : u n*v ∈ Set.Icc (0:ℝ) 1 :=
    ⟨mul_nonneg (hu n).1 hv.1,(mul_le_of_le_one_right (hu n).1 hv.2).trans (hu n).2⟩
  have ha : A ⊆ range N := fun n h' => mem_range.mpr (by have := (h.products n h').2.1; omega)
  have hsafe (n : ℕ) (h' : n ∈ A) (h₀ : u n ≠ 0) : RoundRepair.safe N n := by
    obtain ⟨h₁,h₂,h₃⟩ := h.products n h'
    exact ⟨h₁,h₂,h₃,(hsupp n h₂.le h₀).1⟩
  obtain ⟨S,T,hs,hS,hR,hT,hy,hh⟩ := SupportRound.supported hn hl
    ha h.primes hu hv' hsafe he hr hm hclose
  refine ⟨S,T,hs,fun q _ χ hq => (hh q χ hq).trans ht,⟨hR,?_,?_⟩,hy⟩
  · intro n h'
    rcases mem_union.mp (hS h') with h'|h'
    · obtain ⟨hD,hw⟩ := mem_filter.mp h'
      exact Or.inr ⟨hd' n hD,hsupp n (hd' n hD).2 (left_ne_zero_of_mul hw)⟩
    exact Or.inl h'
  · intro n h'
    obtain ⟨hA,hw⟩ := mem_filter.mp (hT h')
    exact ⟨ha' n hA,hsupp n (h.products n hA).2.1.le hw⟩

def multiple (N m q : ℕ) : Prop :=
  ∃ r : ℕ, 1 ≤ r ∧ (r:ℝ) ≤ root N ∧ q ∣ m*r

theorem closed (N m : ℕ) : ClosedUnder (multiple N m) := by
  rintro q d ⟨r,hr,hu,hq⟩ hd
  exact ⟨r,hr,hu,hd.trans hq⟩

theorem below {N m : ℕ} (hm : 1 ≤ m) (h : (m:ℝ) ≤ root N) :
    ∀ q, multiple N m q → (q:ℝ) ≤ N := by
  rintro q ⟨r,hr,hu,hq⟩
  refine (Nat.cast_le (α:=ℝ) |>.mpr (Nat.le_of_dvd (Nat.mul_pos hm hr) hq)).trans ?_
  rw [Nat.cast_mul]
  exact (mul_le_mul h hu (by positivity) ((Nat.cast_nonneg _).trans h)).trans_eq
    (Real.mul_self_sqrt (Nat.cast_nonneg _))

theorem supported {N m n : ℕ} (hm : 2 ≤ m) (hu : (m:ℝ) ≤ L N^2)
    (hN : 2*L N^2 < N) (hn : 2*n ≤ N) (hh : hit N m n ≠ 0) :
    ¬(N-n).Prime ∧ m ∣ N-n := by
  have hd : m ∣ N-n := by
    unfold hit at hh
    simp only [ZMod.natCast_eq_natCast_iff] at hh
    exact (Nat.modEq_iff_dvd' (by omega : n ≤ N)).mp
      (of_not_not (fun h => hh (ite_eq_right h))).symm
  have ht : 2*m < N := by exact_mod_cast (show 2*(m:ℝ) < N by linarith)
  refine ⟨fun hp => ?_,hd⟩
  rcases (Nat.dvd_prime hp).mp hd with h|h <;> omega

end
end LocalWeight
