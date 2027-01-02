import GoldbachPolarFinal

/-!
# Preserve a lower quota while rounding all character tests

An affine term is subtracted from the exponential potential. The last unit
of a required integral quota costs more than a violation can save.
-/

namespace RelayRound
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open PolarStep PolarDescent PolarFamily PolarDomain PolarSpace PolarForm

open PolarPotential
variable {l B : ℝ} {N i j K M : ℕ} {U : Finset ℕ} {x y b : ℕ → ℝ}
  {F : Finset (ℕ → ℝ)}

theorem tangent (hl : 0 < l) (hs : 16*l ≤ 1) (hf : ∀ f ∈ F, ∀ k, |f k| ≤ 1)
    (hy : Valid N U y) (hi : i ∈ U) (hj : j ∈ U) (hne : i ≠ j)
    (d : ℝ) (hd : 0 < d) (ht : d ≤ 1) :
    phi U F l x (step y i j d) ≤ phi U F l x y + d * derivative U F l x y i j := by
  unfold phi derivative
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun f h => ?_
  have hb : |PolarPotential.slope l y f i j| ≤ 3*l :=
    PolarTangent.coeff hl hs (hf f h i) (hf f h j) (hy.1 i) (hy.1 j)
  have hu := PolarTangent.tangent hl hs hb ((abs_of_pos hd).le.trans ht)
  have he : term U l x (step y i j d) f =
      term U l x y f * exp (d*PolarPotential.slope l y f i j - 16*l^2*d^2) := by
    unfold term PolarPotential.slope
    rw [← exp_add,PolarStep.linear hi hj hne,quadratic hi hj hne]
    congr 1
    ring
  rw [he]
  exact (mul_le_mul_of_nonneg_left hu (exp_pos _).le).trans_eq (by unfold term;ring)

theorem choose (hl : 0 < l) (hs : 16*l ≤ 1) (hf : ∀ f ∈ F, ∀ k, |f k| ≤ 1)
    (x b : ℕ → ℝ) (c : ℝ) :
    eitherWay N U (fun y => phi U F l x y - c * testSum U y b) := by
  intro y hy i hi j hj hn
  have aux (i j : ℕ) (hi : i ∈ U) (hj : j ∈ U) (hne : i ≠ j)
      (h : derivative U F l x y i j ≤ c*(b i-b j)) :
      safe (fun v => phi U F l x v - c * testSum U v b) y i j := by
    intro d hd ht
    dsimp only
    rw [PolarStep.linear hi hj hne]
    linarith only [tangent (x:=x) hl hs hf hy hi hj hne d hd ht,
      mul_le_mul_of_nonneg_left h hd.le]
  rcases le_total (derivative U F l x y i j) (c*(b i-b j)) with h|h
  · exact Or.inl (aux _ _ hi hj hn h)
  exact Or.inr (aux _ _ hj hi hn.symm (by rw [PolarPotential.reverse];linarith only [h]))

def cost (N : ℕ) (l B : ℝ) := (10*log N + 32*l^2*B)/l

theorem positive {N : ℕ} (hn : 0 < N) : (probes N).Nonempty := by
  have hp : (1:ℝ) ≤ sqrt N := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hb := belongs (1 : DirichletCharacter ℂ 1) (by simpa using hp : ((1:ℕ):ℝ) ≤ sqrt N)
  exact ⟨_,mem_biUnion.mpr ⟨_,hb,mem_insert_self _ _⟩⟩

theorem charge (hn : 2 ≤ N)
    (hp : phi U (probes N) l x y ≤ 4*N*exp (16*l^2*B)*(1+N))
    (hi : integralOn U y) (f : ℕ → ℝ) (hf : f ∈ probes N) :
    l*(testSum U y f - testSum U x f) ≤ 5*log N + 16*l^2*B := by
  have h := (single_le_sum (s:=probes N) (f:=term U l x y)
    (fun _ _ => (exp_pos _).le) hf).trans hp
  rw [term,PolarRound.zero hi,mul_zero,add_zero] at h
  have hN : (2:ℝ) ≤ N := by exact_mod_cast hn
  have h₁ : 4*(N:ℝ)*(1+N) ≤ (N:ℝ)^5 := by
    have h₂ : (8:ℝ) ≤ (N:ℝ)^3 := by
      exact (by norm_num : (8:ℝ) ≤ 2^3).trans (pow_le_pow_left₀ (by norm_num) hN 3)
    nlinarith only [mul_le_mul_of_nonneg_right h₂ (sq_nonneg (N:ℝ)),
      mul_le_mul_of_nonneg_right (show 1 ≤ (N:ℝ) by linarith) (Nat.cast_nonneg (α:=ℝ) N)]
  apply Real.exp_le_exp.mp
  rw [Real.exp_add,show 5*log N = log ((N:ℝ)^5) by rw [Real.log_pow];norm_num,
    Real.exp_log (by positivity)]
  exact h.trans (by rw [mul_right_comm];exact mul_le_mul_of_nonneg_right h₁ (exp_pos _).le)

theorem round (hn : 2 ≤ N) (hl : 0 < l) (hs : 16*l ≤ 1)
    (ha : ∀ i ∈ U, i+i ≠ N) (hv : Valid N U x) (hw : weight U x = M)
    (hk : (K:ℝ) ≤ testSum U x b) (hm : variance U x ≤ 2*B)
    (hb : ∀ S ⊆ U, ∃ r : ℕ, r ≤ N ∧ ∑ i ∈ S, b i = (r:ℝ)) :
    ∃ S, Legal N U S ∧ S.card = M ∧ (K:ℝ) ≤ ∑ i ∈ S, b i ∧
      ∀ z ∈ bank N, ‖total S z - dot U x z‖ ≤ cost N l B := by
  let c := 4*N*exp (16*l^2*B)
  have hn' : 0 < N := by omega
  have hc : 0 < c := by unfold c;positivity
  have h₀ : phi U (probes N) l x x ≤ c := by
    have he : phi U (probes N) l x x =
        ((probes N).card:ℝ)*exp (8*l^2*variance U x) := by simp [phi,term]
    rw [he]
    have h₁ : ((probes N).card:ℝ) ≤ 4*N := by exact_mod_cast PolarFamily.count N
    refine mul_le_mul h₁ (exp_le_exp.mpr ?_) (exp_pos _).le (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg l)]
  obtain ⟨y,hy,he,hi,hp⟩ := finish ha (choose hl hs
    (fun _ h => PolarFamily.limit (N:=N) h) x b c) hv hw
  obtain ⟨r,hr,hr'⟩ := hb (picked U y) (filter_subset _ _)
  rw [PolarRound.select hi b,hr'] at hp
  have hh : phi U (probes N) l x y ≤ c*(1+(r:ℝ)-K) := by
    linarith only [hp,h₀,mul_le_mul_of_nonneg_left hk hc.le]
  have hp' : 0 < phi U (probes N) l x y :=
    sum_pos (fun _ _ => exp_pos _) (positive hn')
  have hrk : K ≤ r := by
    by_contra! h
    have h' : (r:ℝ)+1 ≤ K := by exact_mod_cast h
    exact (hp'.trans_le hh).not_ge (mul_nonpos_of_nonneg_of_nonpos hc.le (by linarith))
  refine ⟨picked U y,⟨filter_subset _ _,PolarRound.separate hy⟩,
    Nat.cast_injective (R:=ℝ) ((PolarRound.size hi).symm.trans he),
    (Nat.cast_le.mpr hrk).trans_eq hr'.symm,?_⟩
  intro z hz
  have ht : phi U (probes N) l x y ≤ c*(1+(N:ℝ)) := by
    refine hh.trans (mul_le_mul_of_nonneg_left ?_ hc.le)
    linarith only [Nat.cast_le (α:=ℝ) |>.mpr hr,Nat.cast_nonneg (α:=ℝ) K]
  have hd : total (picked U y) z = dot U y z := by
    unfold total dot picked
    rw [sum_filter]
    refine sum_congr rfl fun i hu => ?_
    rcases hi i hu with h|h <;> simp [h]
  rw [hd,cost,le_div_iff₀ hl,mul_comm]
  have hq := PolarBridge.combine (U:=U) (y:=y) (x:=x) (z:=z) hl
    (fun f hf => charge hn ht hi f (mem_biUnion.mpr ⟨_,hz,hf⟩))
  linarith only [hq]

end
end RelayRound
