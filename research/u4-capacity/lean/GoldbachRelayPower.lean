import GoldbachRelayFinal

/-!
# Checking the full complement of a character using convolution powers

This file verifies the inequalities used by the finite audit. The input
tables and their integer arithmetic are independently computed in Python.
-/

namespace RelayPower
open Finset ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
open scoped Classical
noncomputable section

variable {q : ℕ} [NeZero q]
abbrev Row (q : ℕ) := ZMod q → ℂ

def hist (S : Finset ℕ) : Row q := fun r =>
  if IsUnit r then ∑ n ∈ S, (if (n:ZMod q) = r then 1 else 0) else 0

def bias (D A : Finset ℕ) : Row q := hist D - hist A
def value (χ : DirichletCharacter ℂ q) (w : Row q) := ∑ r, w r * χ r
def mass (w : Row q) := ∑ r, ‖w r‖

def square (w : Row q) : Row q := fun r =>
  ∑ i, ∑ j, if i*j = r then w i * w j else 0

def iterate (w : Row q) : ℕ → Row q
  | 0 => w
  | k+1 => square (iterate w k)

theorem read_hist (χ : DirichletCharacter ℂ q) (S : Finset ℕ) :
    value χ (hist S) = test χ S := by
  have ht (r : ZMod q) : hist S r * χ r =
      (∑ n ∈ S, (if (n:ZMod q) = r then (1:ℂ) else 0)) * χ r := by
    by_cases hr : IsUnit r
    · simp [hist,hr]
    rw [MulChar.map_nonunit χ hr,mul_zero,mul_zero]
  unfold value
  simp_rw [ht,sum_mul]
  rw [sum_comm]
  simp [test]

theorem read_bias (χ : DirichletCharacter ℂ q) (D A : Finset ℕ) :
    value χ (bias D A) = test χ D - test χ A := by
  rw [← read_hist,← read_hist]
  simp [bias,value,sub_mul,sum_sub_distrib]

theorem diagonal (χ : DirichletCharacter ℂ q) (w : Row q) :
    value χ (square w) = (value χ w)^2 := by
  simp only [value,square,sum_mul,ite_mul,zero_mul]
  rw [sum_comm,sq,Finset.sum_mul univ (fun i => w i * χ i)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_ite_eq,ite_eq_left (mem_univ _),map_mul]
  ring

theorem powers (χ : DirichletCharacter ℂ q) (w : Row q) (k : ℕ) :
    value χ (iterate w k) = value χ w ^ (2^k : ℕ) := by
  induction k with
  | zero => simp [iterate]
  | succ k ih => rw [iterate,diagonal,ih,pow_succ (2:ℕ) k,pow_mul]

theorem certify {w : Row q} {T : ℝ} {k : ℕ} (ht : 0 ≤ T)
    (h : mass (iterate w k) ≤ T^(2^k : ℕ)) (χ : DirichletCharacter ℂ q) :
    ‖value χ w‖ ≤ T := by
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) ht (by positivity : (2^k : ℕ) ≠ 0)).mp
  rw [← norm_pow,← powers]
  refine (norm_sum_le _ _).trans (le_trans ?_ h)
  exact sum_le_sum fun i _ => by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)

def remove (D A : Finset ℕ) (ψ : DirichletCharacter ℂ q) (c : ℝ) (b : ℂ) : Row q :=
  fun i => (c:ℂ) * bias D A i - b * ψ i

theorem others {D A : Finset ℕ} {ψ : DirichletCharacter ℂ q} (hs : ψ*ψ = 1)
    {T c : ℝ} {b : ℂ} {k : ℕ} (ht : 0 ≤ T) (hc : 0 < c)
    (h : mass (iterate (remove D A ψ c b) k) ≤ (c*T)^(2^k : ℕ))
    (χ : DirichletCharacter ℂ q) (hne : χ ≠ ψ) : ‖test χ D - test χ A‖ ≤ T := by
  have he : ψ*χ ≠ 1 := fun hh => hne (mul_left_cancel (hh.trans hs.symm))
  have ho : ∑ i, ψ i * χ i = 0 := MulChar.sum_eq_zero_of_ne_one he
  have hid : value χ (remove D A ψ c b) = (c:ℂ) * (test χ D - test χ A) := by
    rw [← read_bias]
    simp only [value,remove,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum,ho,mul_zero,sub_zero]
  have hb := certify (mul_nonneg hc.le ht) h χ
  rw [hid,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc] at hb
  exact le_of_mul_le_mul_left hb hc

omit [NeZero q] in
theorem exclude {D A : Finset ℕ}
    (χ : DirichletCharacter ℂ q) (hd : ∀ d ∈ D, (χ (d:ZMod q)).re = 1) :
    (D.card:ℝ) ≤
      ((A.filter (fun i : ℕ => 0 < (χ (i:ZMod q)).re)).card:ℝ) +
        ‖test χ A - test χ D‖ := by
  let S := A.filter (fun i : ℕ => 0 < (χ (i:ZMod q)).re)
  have hD : (test χ D).re = (D.card:ℝ) := by
    rw [test,Complex.re_sum,sum_congr rfl hd];simp
  have hA : (test χ A).re ≤ (S.card:ℝ) := by
    rw [test,Complex.re_sum,show (S.card:ℝ) = ∑ _i ∈ S, (1:ℝ) by simp]
    unfold S
    rw [sum_filter]
    apply Finset.sum_le_sum
    intro i _
    split
    · exact (Complex.re_le_norm _).trans (χ.norm_le_one _)
    · exact le_of_not_gt (by assumption)
  have he := Complex.re_le_norm (test χ D - test χ A)
  rw [Complex.sub_re,norm_sub_rev,hD] at he
  change (D.card:ℝ) ≤ (S.card:ℝ) + _
  linarith only [he,hA]

omit [NeZero q] in
theorem screen {N : ℕ} {D A Q : Finset ℕ} {T : ℝ} (hs : Shape N D A)
    (χ : DirichletCharacter ℂ q) (hd : ∀ d ∈ D, (χ (d:ZMod q)).re = 1)
    (hq : ∀ r ∈ Q, gap r A D ≤ T) (ht : ‖test χ A - test χ D‖ ≤ T) :
    (D.card:ℝ) ≤
      (((PolarScreen.leftOver N D Q).filter (fun i : ℕ => 0 < (χ (i:ZMod q)).re)).card:ℝ) +
      (∑ r ∈ Q, ((SignalLift.losses r D).card:ℝ)) + (Q.card+1:ℝ)*T := by
  let S := A.filter (fun i : ℕ => 0 < (χ (i:ZMod q)).re)
  let R := (PolarScreen.leftOver N D Q).filter (fun i : ℕ => 0 < (χ (i:ZMod q)).re)
  have hi : S ⊆ R ∪ Q.biUnion (fun r => SignalLift.losses r A) := by
    intro i h
    obtain ⟨ha,hp⟩ := mem_filter.mp h
    apply mem_union.mpr
    by_cases hv : ∀ r ∈ Q, i.Coprime r
    · exact Or.inl (mem_filter.mpr ⟨mem_filter.mpr ⟨(PolarDomain.split hs).2.1 ha,hv⟩,hp⟩)
    push Not at hv
    obtain ⟨r,hr,he⟩ := hv
    exact Or.inr (mem_biUnion.mpr ⟨r,hr,mem_filter.mpr ⟨ha,he⟩⟩)
  have hu : (S.card:ℝ) ≤ R.card + (∑ r ∈ Q, ((SignalLift.losses r A).card:ℝ)) := by
    have h := (card_le_card hi).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left card_biUnion_le _))
    exact_mod_cast h
  have hh (r : ℕ) (hr : r ∈ Q) :
      ((SignalLift.losses r A).card:ℝ) ≤ (SignalLift.losses r D).card + T := by
    have he := hq r hr
    rw [FanFactor.gap_formula r hs.2.2.1] at he
    linarith only [(abs_le.mp he).1]
  have hb := sum_le_sum hh
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hb
  have hx : (D.card:ℝ) ≤ (S.card:ℝ) + ‖test χ A - test χ D‖ := exclude χ hd
  change (D.card:ℝ) ≤ (R.card:ℝ) + _ + _
  linarith only [hx,hu,hb,ht]

/-- Pairwise disjoint sets of failed nonprincipal tests force distinct choices. -/
theorem necessary {ι : Type} {N : ℕ} {T : ℝ} (F : Finset ι) (D A : ι → Finset ℕ)
    (I : Finset (ℕ → ℂ)) (hi : I ⊆ PolarFamily.bank N)
    (hp : ∀ j ∈ F, RelayGate.Passes (RelayGate.basic N) T (D j) (A j))
    (hf : ∀ j ∈ F, ¬RelayGate.Passes I T (D j) (A j))
    (hu : ∀ z ∈ PolarFamily.bank N, ∀ j ∈ F, ∀ k ∈ F,
      T < ‖PolarDomain.total (A j) z - PolarDomain.total (D j) z‖ →
      T < ‖PolarDomain.total (A k) z - PolarDomain.total (D k) z‖ → j = k) :
    F.card ≤ (I \ RelayGate.basic N).card := by
  have hx (j : ι) (hj : j ∈ F) : ∃ z ∈ I, T <
      ‖PolarDomain.total (A j) z - PolarDomain.total (D j) z‖ := by
    by_contra! h
    exact hf j hj h
  choose! z hz hh using hx
  apply card_le_card_of_injOn z
  · intro j hj
    exact mem_sdiff.mpr ⟨hz j hj,fun h => (hh j hj).not_ge (hp j hj _ h)⟩
  intro j hj k hk he
  exact hu _ (hi (hz j hj)) _ hj _ hk (hh j hj) (by rw [he];exact hh k hk)

end
end RelayPower
