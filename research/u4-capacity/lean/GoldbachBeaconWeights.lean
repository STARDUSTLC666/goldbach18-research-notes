import GoldbachBeaconTransfer
import GoldbachProductBand

/-!
# Sieve weights restricted to prime factors from a prescribed set
-/

namespace BeaconWeights
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PeriodicSieve PrimeFamilies
open scoped Classical Topology ComplexConjugate
noncomputable section

open SquareSieve SieveDiagonal ProductMean ProductSeries PeriodAverage BeaconTransfer

variable {N z P Q B R : ℕ}

def trim (P N : ℕ) (w : Coeff z) (n : ℕ) : ℝ :=
  (∑ d ∈ Icc 1 z, if d ∣ P then w.atom N d n else 0)^2

theorem good_primes (z : ℕ) : good z.primesLE := fun _ h => (Nat.mem_primesLE.mp h).2

theorem short (P N : ℕ) (w : Coeff z) :
    series P (z^2) (z^2) (trim P N w) := by
  apply ProductSeries.square
  refine ⟨ℕ,Icc 1 z,fun d n => if d ∣ P then w.atom N d n else 0,by simp,fun _ => rfl,?_⟩
  intro d hd
  obtain ⟨hd₁,hd₂⟩ := mem_Icc.mp hd
  by_cases hp : d ∣ P
  · simp only [ite_eq_left hp]
    exact ⟨fun n => w.atom_bound N n hd,d,hd₁,hd₂,hp,w.atom_period N d⟩
  simp only [ite_eq_right hp]
  exact ⟨by simp,1,by decide,w.pos,one_dvd _,fun _ _ _ => rfl⟩

theorem periodic {f : ℕ → ℝ} (h : series P B Q f) : PeriodicAt P f := by
  obtain ⟨ι,I,g,_,he,hu⟩ := h
  intro x y hxy
  rw [he,he]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨_,q,_,_,hd,hq⟩ := hu i hi
  exact hq x y (hxy.of_dvd hd)

theorem product {f g : ℕ → ℝ} {D : ℕ} (hf : series P B Q f) (hg : series R D N g) :
    series (P*R) (B*D) (Q*N) (fun n => f n * g n) := by
  obtain ⟨ι,I,u,hi,hu,ha⟩ := hf
  obtain ⟨κ,J,v,hj,hv,hb⟩ := hg
  refine ⟨ι × κ,I ×ˢ J,fun i n => u i.1 n * v i.2 n,?_,?_,?_⟩
  · rw [card_product]
    exact Nat.mul_le_mul hi hj
  · intro n
    dsimp only
    rw [hu,hv,sum_product,sum_mul]
    simp_rw [mul_sum]
  rintro ⟨i,j⟩ hij
  obtain ⟨hi,hj⟩ := mem_product.mp hij
  obtain ⟨h₁,a,ha',ha₁,ha₂,ha₃⟩ := ha i hi
  obtain ⟨h₂,b,hb',hb₁,hb₂,hb₃⟩ := hb j hj
  refine ⟨fun n => ?_,a*b,Nat.mul_pos ha' hb',Nat.mul_le_mul ha₁ hb₁,
    Nat.mul_dvd_mul ha₂ hb₂,?_⟩
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (h₂ _)).trans (h₁ _)
  exact fun _ _ e => congrArg₂ (· * ·) (ha₃ _ _ (e.of_dvd (dvd_mul_right _ _)))
    (hb₃ _ _ (e.of_dvd (dvd_mul_left _ _)))

theorem full (he : Even N) (hz : 1 ≤ z) :
    series (value z.primesLE) (z^2) (z^2) ((coeffs he hz).kernel N).weight := by
  have hw : trim (value z.primesLE) N (coeffs he hz) = ((coeffs he hz).kernel N).weight := by
    ext n
    rw [trim,Coeff.value]
    refine congrArg (fun x : ℝ => x^2) (sum_congr rfl fun d hd => ?_)
    by_cases h : Squarefree d
    · exact ite_eq_left (divides h (mem_Icc.mp hd).2)
    simp [Coeff.atom,coeffs,coef,h]
  rw [← hw]
  exact short _ _ _

theorem average {f : ℕ → ℝ} (k : Kernel Q) (hp : 0 < P)
    (hf : PeriodicAt P f) (he : ∀ n, f n = k.weight n) : mean P f = k.energy := by
  let L := P * Q.factorial
  have hL : 0 < L := Nat.mul_pos hp (Nat.factorial_pos Q)
  rw [← lift hL hp (dvd_mul_right _ _) hf,funext he]
  unfold Kernel.weight Kernel.energy
  rw [average_sum]
  refine sum_congr rfl fun q hq => ?_
  obtain ⟨ha,hb⟩ := mem_Icc.mp hq
  exact lift hL ha (dvd_mul_of_dvd_right (Nat.dvd_factorial ha hb) _) (k.periodic q hq)

theorem computed (he : Even N) (hz : 1 ≤ z) :
    mean (value z.primesLE) ((coeffs he hz).kernel N).weight ≤
    1 / SieveFamily.total N z := by
  rw [average ((coeffs he hz).kernel N) (good_primes z).pos (periodic (full he hz)) (fun _ => rfl),
    ← diagonal_mass he hz]
  exact FiniteEnergy.Diagonal.bound _

end
end BeaconWeights
