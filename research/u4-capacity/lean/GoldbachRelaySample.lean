import GoldbachPolarFinal

/-!
# Sampling real projections in arbitrary complex directions

The directions cost no extra tests. The final subfamily consists of the
underlying complex characters, with duplicates removed.
-/

namespace RelaySample
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open PolarStep PolarDescent PolarFamily PolarDomain PolarSpace PolarForm

open PolarWalk

def ray (N : ℕ) (f : ℕ → ℝ) :=
  ∃ i : Coord N, ∃ u : ℂ, ‖u‖ ≤ 1 ∧ f = fun k => (conj u * i.val k).re

def mix (N : ℕ) (h : ℕ → ℝ) :=
  (∀ k, |h k| ≤ 1) ∧ ∀ y : ℕ → ℝ,
    ∃ f, ray N f ∧ testSum (range N) y f ≤ testSum (range N) y h

variable {N m : ℕ} {l c T : ℝ} {h : ℕ → ℝ} {D A : Finset ℕ}

theorem bounded {f : ℕ → ℝ} (hf : ray N f) (k : ℕ) : |f k| ≤ 1 := by
  obtain ⟨i,u,hu,rfl⟩ := hf
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,RCLike.norm_conj]
  exact (mul_le_of_le_one_right (norm_nonneg _) (PolarMix.atom_bound i k)).trans hu

theorem normalized (hn : 2 ≤ N) (w : Values N) (hc : 0 < c) (hp : PolarForm.price w ≤ c) :
    mix N (fun k => poly 0 w k / c) := by
  constructor
  · intro k
    have he : |poly 0 w k| ≤ PolarForm.price w := by
      simp only [poly,form,mark,zero_mul,zero_add]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul,RCLike.norm_conj]
      exact mul_le_of_le_one_right (norm_nonneg _) (PolarMix.atom_bound i k)
    rw [abs_div,abs_of_pos hc,div_le_iff₀ hc,one_mul]
    exact he.trans hp
  intro y
  have hn' : (1:ℝ) ≤ sqrt N := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ N by omega))
  have hz := belongs (1 : DirichletCharacter ℂ 1) (by simpa using hn' : ((1:ℕ):ℝ) ≤ sqrt N)
  let z := fun i : Coord N => dot (range N) y i.val
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => ‖z i‖) ⟨⟨_,hz⟩,mem_univ _⟩
  let u := -PolarEdge.shift 1 (z i)
  have hu : ‖u‖ ≤ 1 := by unfold u;rw [norm_neg];exact PolarEdge.short zero_le_one _
  let f := fun k => (conj u * i.val k).re
  refine ⟨f,⟨i,u,hu,rfl⟩,?_⟩
  have hid : testSum (range N) y f = -‖z i‖ := by
    have he : testSum (range N) y f = (conj u * z i).re := by
      simp only [testSum,f,z,dot,mul_sum,Complex.re_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [← Complex.re_ofReal_mul,mul_left_comm]
    rw [he,show u = -PolarEdge.shift 1 (z i) from rfl,map_neg,neg_mul,Complex.neg_re]
    have hh := PolarEdge.cost 1 (z i)
    rw [one_mul] at hh
    simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im] at hh ⊢
    linarith only [hh]
  have hb (j : Coord N) : -‖z i‖ * ‖w j‖ ≤ (conj (w j)*z j).re := by
    have ht := PolarEdge.charge (z:=w j) (a:=-z j) (T:=‖z i‖)
      (by rw [norm_neg];exact hi j (mem_univ _))
    rw [mul_neg,Complex.neg_re] at ht
    linarith only [ht]
  have he : testSum (range N) y (fun k => poly 0 w k / c) =
      testSum (range N) y (poly 0 w) / c := by simp [testSum,mul_div_assoc,sum_div]
  rw [hid,he,le_div_iff₀ hc,eval_relaxed,zero_mul,zero_add]
  refine (mul_le_mul_of_nonpos_left hp (neg_nonpos.mpr (norm_nonneg _))).trans ?_
  rw [PolarForm.price,mul_sum]
  exact sum_le_sum fun j _ => hb j

-- The walk uses the scalar bound from PolarWalk, now with all directions.
theorem next_test (hh : mix N h) (hl : 0 < l) (ht : 2*l ≤ 1) (x : ℕ → ℝ) :
    ∃ f, ray N f ∧ PolarWalk.power N (fun k => x k + l*(f k - h k)) ≤ PolarWalk.power N x * exp (4*l^2) := by
  let y := fun k => l * grad (x k)
  obtain ⟨f,hf,he⟩ := hh.2 y
  refine ⟨f,hf,?_⟩
  have hv : 0 ≤ PolarWalk.power N x := sum_nonneg fun i _ => by unfold mass; positivity
  have hu (k : ℕ) (_ : k ∈ range N) :
      mass (x k + l*(f k - h k)) ≤
        mass (x k)*(1+4*l^2) + (y k*f k - y k*h k) := by
    rw [← mul_sub]
    exact scalar hl ht _ _ ((abs_sub _ _).trans (by linarith only [bounded hf k,hh.1 k]))
  refine (sum_le_sum hu).trans ?_
  rw [sum_add_distrib,sum_sub_distrib,← sum_mul]
  exact (add_le_of_nonpos_right (sub_nonpos.mpr he)).trans
    (mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp (4*l^2)]) hv)

theorem run (hh : mix N h) (hl : 0 < l) (ht : 2*l ≤ 1) (m : ℕ) :
    ∃ s : List (ℕ → ℝ), s.length = m ∧ (∀ f ∈ s, ray N f) ∧
      PolarWalk.power N (PolarWalk.residual l h s) ≤ 2*N * exp (4*l^2*m) := by
  induction m with
  | zero =>
    refine ⟨[],rfl,by simp,?_⟩
    simp [PolarWalk.power,PolarWalk.residual,mass,mul_comm]
    linarith
  | succ m ih =>
    obtain ⟨s,hs,ha,hb⟩ := ih
    obtain ⟨f,hf,hc⟩ := next_test hh hl ht (PolarWalk.residual l h s)
    refine ⟨f::s,by simp [hs],by simpa using And.intro hf ha,?_⟩
    have e : PolarWalk.residual l h (f::s) = fun k => PolarWalk.residual l h s k + l*(f k-h k) := by
      funext k
      simp [PolarWalk.residual]
      ring
    rw [e]
    refine hc.trans ((mul_le_mul_of_nonneg_right hb (exp_pos _).le).trans_eq ?_)
    rw [mul_assoc,← exp_add,Nat.cast_succ,mul_add (4*l^2),mul_one]

theorem identify {s : List (ℕ → ℝ)} (ha : ∀ f ∈ s, ray N f) :
    ∃ I : Finset (Coord N), I.card ≤ s.length ∧
      ∀ (D A : Finset ℕ) (T : ℝ), (∀ i ∈ I, ‖total D i.val - total A i.val‖ ≤ T) →
      (∑ k ∈ D, s.sum k) - (∑ k ∈ A, s.sum k) ≤ s.length*T := by
  induction s with
  | nil => exact ⟨∅,by simp,by simp⟩
  | cons f s ih =>
    obtain ⟨I,hI,h⟩ := ih (fun g hg => ha _ (List.mem_cons_of_mem _ hg))
    obtain ⟨i,u,hu,rfl⟩ := ha f (List.mem_cons_self ..)
    refine ⟨insert i I,(card_insert_le _ _).trans (Nat.succ_le_succ hI),?_⟩
    intro D A T ht
    have hx := h D A T (fun j hj => ht _ (mem_insert_of_mem hj))
    have hy : (conj u * (total D i.val - total A i.val)).re ≤ T := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul,RCLike.norm_conj]
      exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans (ht _ (mem_insert_self _ _))
    simp only [total,mul_sub,mul_sum,Complex.sub_re,Complex.re_sum] at hy
    simp only [List.sum_cons,Pi.add_apply,sum_add_distrib,List.length_cons,Nat.cast_succ]
    linarith only [hx,hy]

end
end RelaySample
