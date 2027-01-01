import GoldbachWaveSplit

/-!
# Only two boundary disks can see a change after a short rotation
-/

namespace WaveBoundary
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open WaveChord WaveFourier ZMod

theorem two {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (h : ‖u-1‖ = ‖v-1‖) :
    u = v ∨ u = conj v := by
  have hr : u.re = v.re := by
    linarith only [WaveSplit.chord hu,WaveSplit.chord hv,congrArg (fun x : ℝ => x^2) h]
  have hh := hu.trans hv.symm
  have he : u.re*u.re+u.im*u.im = v.re*v.re+v.im*v.im := by
    rw [← Complex.normSq_apply,← Complex.normSq_apply,Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq,hh]
  rw [hr] at he
  have hi : (u.im-v.im)*(u.im+v.im)=0 := by linarith only [he]
  rcases mul_eq_zero.mp hi with hi|hi
  · exact Or.inl (Complex.ext hr (sub_eq_zero.mp hi))
  exact Or.inr (Complex.ext (by simpa) (by rw [Complex.conj_im];linarith only [hi]))

theorem ends {z : ℂ} (hz : ‖z‖ = 1) (δ : ℝ) :
    ∃ p r : ℂ, ‖p‖ = 1 ∧ ‖r‖ = 1 ∧
      ∀ u : ℂ, ‖u‖ = 1 → ‖u-z‖ = δ → u = p ∨ u = r := by
  have ht (x : ℂ) : ‖conj z * x - 1‖ = ‖x-z‖ := by
    rw [← ArcKernel.unit hz,← mul_sub,norm_mul,Complex.norm_conj,hz,one_mul]
  have ha (x : ℂ) : z * (conj z * x) = x := by
    rw [← mul_assoc,mul_comm z,ArcKernel.unit hz,one_mul]
  by_cases e : ∃ v : ℂ, ‖v‖ = 1 ∧ ‖v-z‖ = δ
  · obtain ⟨v,hv,he⟩ := e
    refine ⟨v,z * conj (conj z * v),hv,by simp [hz,hv],?_⟩
    intro u hu hu'
    have hh := two (u:=conj z * u) (v:=conj z * v) (by simp [hz,hu])
      (by simp [hz,hv]) (by rw [ht,ht,he,hu'])
    rcases hh with h|h
    · exact Or.inl (by simpa only [ha] using congrArg (fun x => z*x) h)
    exact Or.inr (by simpa only [ha] using congrArg (fun x => z*x) h)
  exact ⟨1,1,norm_one,norm_one,fun u hu h => (e ⟨u,hu,h⟩).elim⟩

theorem crossing {u z : ℂ} {a δ : ℝ} (ha : 0 ≤ a) (hu : ‖u‖ = 1)
    (h : ¬(‖rot a * u-z‖ ≤ δ ↔ ‖u-z‖ ≤ δ)) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ ‖w-z‖ = δ ∧ ‖u-w‖ ≤ a := by
  let f := fun s => ‖rot s * u-z‖
  have hc : ContinuousOn f (Set.Icc 0 a) := by unfold f rot; fun_prop
  have hf : f 0 = ‖u-z‖ := by simp [f,rot]
  have hi : δ ∈ f '' Set.Icc 0 a := by
    change ¬(f a ≤ δ ↔ ‖u-z‖ ≤ δ) at h
    rw [← hf] at h
    by_cases he : f a ≤ δ
    · exact intermediate_value_Icc' ha hc ⟨he, (lt_of_not_ge
        (fun h₁ => h (iff_of_true he h₁))).le⟩
    have hh : f 0 ≤ δ := by by_contra! hh; exact h (iff_of_false he (not_le.mpr hh))
    exact intermediate_value_Icc ha hc ⟨hh,(lt_of_not_ge he).le⟩
  obtain ⟨s,hs,he⟩ := hi
  refine ⟨rot s * u,by rw [norm_mul,unit,hu,one_mul],he,?_⟩
  rw [norm_sub_rev,show rot s * u-u = (rot s-1)*u by ring,norm_mul,hu,mul_one]
  exact (close s hs.1).trans hs.2

theorem move {n : ℕ} [NeZero n] {z : ℂ} {δ L : ℝ} (hz : ‖z‖ = 1)
    (hl : 0 < L) (t : ZMod n) {s : ℕ} (hs : s ∈ range (WaveChord.length n L)) :
    ∃ p r : ℂ, ‖p‖ = 1 ∧ ‖r‖ = 1 ∧ ∀ u : ℂ, ‖u‖ = 1 →
      ¬(‖u-z*stdAddChar (t-(s:ZMod n))‖ ≤ δ ↔ ‖u-z*stdAddChar t‖ ≤ δ) →
      ‖u-p‖ ≤ 128/L ∨ ‖u-r‖ ≤ 128/L := by
  obtain ⟨p,r,hp,hr,he⟩ := ends (z:=z*stdAddChar t) (by rw [norm_mul,modulus,hz,one_mul]) δ
  refine ⟨p,r,hp,hr,?_⟩
  intro u hu h
  have hv : ‖u-z*stdAddChar (t-(s:ZMod n))‖ = ‖rot (2*π*s/n)*u-z*stdAddChar t‖ := by
    rw [← formula (n:=n),← one_mul ‖u-z*stdAddChar (t-(s:ZMod n))‖,← modulus (s:ZMod n),
      ← norm_mul,mul_sub,mul_left_comm _ z,← AddChar.map_add_eq_mul,add_sub_cancel]
  rw [hv] at h
  obtain ⟨w,hw,hd,ha⟩ := crossing (by positivity) hu h
  have hi := ha.trans (WaveChord.small hl hs)
  rcases he w hw hd with rfl|rfl
  · exact Or.inl hi
  exact Or.inr hi

end
end WaveBoundary
