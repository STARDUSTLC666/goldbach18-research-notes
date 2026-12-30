import GoldbachProfile

/-!
# Original U4, movable divisor intervals on both sides of the swap

SliceSupport.combined bounds a union of reflected divisor classes.
SliceWindow.estimate controls a movable interval with a power of log width.
ClassInterval.deleted and ClassInterval.added use a separate, smaller cutoff.
SliceGraph.arbitrary_exclusion fixes the matching before deleting vertices.
SliceReduction.exact_intervals leaves SliceReduction.Claim open.
-/

/-!
# The sieve on an affine progression with a locally invertible step
-/
namespace ClassProgression
open Finset Real PeriodicSieve SquareSieve
open scoped Classical
noncomputable section

theorem shifted_mean {q b : ℕ} (hq : 0 < q)
    {g : ℕ → ℝ} (hg : PeriodicAt q g) :
    mean q (fun r => g (r+b)) = mean q g := by
  let F (x : ℕ) := (x+b) % q
  have hi : Set.InjOn F (range q : Set ℕ) := by
    intro x hx y hy h
    have hm : x ≡ y [MOD q] := Nat.ModEq.add_right_cancel (Nat.ModEq.refl b) h
    exact (Nat.mod_eq_of_lt (mem_range.mp hx)).symm.trans
      (Eq.trans hm (Nat.mod_eq_of_lt (mem_range.mp hy)))
  have he : (range q).image F = range q := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr ?_) (card_image_of_injOn hi).ge
    exact fun x _ => mem_range.mpr (Nat.mod_lt _ hq)
  unfold mean
  congr 1
  calc
    _ = ∑ x ∈ range q, g (F x) := sum_congr rfl (fun x _ => hg _ _ (Nat.mod_modEq _ _).symm)
    _ = ∑ x ∈ (range q).image F, g x := (sum_image hi).symm
    _ = _ := by rw [he]

theorem progression {Q : ℕ} (k : Kernel Q) (a b R : ℕ)
    (ha : ∀ q ∈ Icc 1 Q, a.Coprime q) :
    ∑ r ∈ range R, k.weight (a*r+b) ≤ (R:ℝ) * k.energy + (Q:ℝ)^4 := by
  have h (q : ℕ) (hq : q ∈ Icc 1 Q) :
      ∑ r ∈ range R, k.term q (a*r+b) ≤
      (R:ℝ) * mean q (k.term q) + (Q:ℝ)*(Q:ℝ)^2 := by
    obtain ⟨hq₁,hq₂⟩ := mem_Icc.mp hq
    have hg : PeriodicAt q (fun x => k.term q (x+b)) :=
      fun _ _ he => k.periodic q hq _ _ (he.add_right _)
    have hm := mean_bound hq₁ (g:=fun r => k.term q (a*r+b))
      (fun _ _ he => hg _ _ (he.mul_left a)) (fun r => k.bound q hq _) R
    rw [mean_mul hq₁ (ha q hq) hg,shifted_mean hq₁ (k.periodic q hq)] at hm
    exact hm.trans (by gcongr)
  unfold Kernel.weight
  rw [sum_comm]
  refine (sum_le_sum h).trans_eq ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,Kernel.energy]
  simp
  ring

theorem survives {z M b : ℕ} (w : Coeff z)
    (h : ∀ p ∈ z.primesLE, ¬p ∣ b ∧ ¬b ≡ M [MOD p]) :
    (w.kernel M).weight b = 1 := by
  rw [w.value,Coeff.linear,sum_eq_single_of_mem 1 (mem_Icc.mpr ⟨le_rfl,w.pos⟩)]
  · simp [Coeff.atom,w.unit,Nat.ModEq,Nat.mod_one]
  intro d hd hne
  have hp := Nat.minFac_prime hne
  have hdv := Nat.minFac_dvd d
  have hle := (Nat.le_of_dvd (mem_Icc.mp hd).1 hdv).trans (mem_Icc.mp hd).2
  obtain ⟨h₁,h₂⟩ := h _ (Nat.mem_primesLE.mpr ⟨hle,hp⟩)
  have hn : ¬ b*b ≡ b*M [MOD d] := fun he =>
    h₂ (Nat.ModEq.cancel_left_of_coprime (hp.coprime_iff_not_dvd.mpr h₁) (he.of_dvd hdv))
  rw [Coeff.atom,ite_eq_right hn]

end
end ClassProgression

/-!
# A single affine coordinate for the prime factor and the divided complement

On primes dividing m we test (N-a)/m. At the other primes we test a.
The multiplier is invertible at every modulus in the quadratic expansion.
-/
namespace ClassLift
open Finset PrimeFamilies
open scoped Classical
noncomputable section

def others (Q m : ℕ) := Q.primesLE.filter (fun l => ¬l ∣ m)
def T (Q m : ℕ) := value (others Q m)
def w (Q m : ℕ) := m ^ (T Q m).totient
def slope (Q m p : ℕ) := p * (w Q m * m + T Q m * (m-1))
def start (Q m p j k : ℕ) := w Q m * (p*j) + T Q m * k

theorem good_others (Q m : ℕ) : good (others Q m) :=
  fun _ hl => (Nat.mem_primesLE.mp (mem_filter.mp hl).1).2

theorem coprime (Q m : ℕ) : m.Coprime (T Q m) := by
  by_contra h
  obtain ⟨l,hl,h₁,h₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hv : l ∈ (value (others Q m)).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hl,h₂,(good_others _ _).pos.ne'⟩
  rw [(good_others Q m).pf] at hv
  exact (mem_filter.mp hv).2 h₁

theorem masked {Q m l : ℕ} (hl : l.Prime) (hd : l ∣ m) :
    l ∣ w Q m ∧ ¬l ∣ T Q m := by
  refine ⟨hd.trans (dvd_pow_self _ (Nat.totient_pos.mpr (good_others Q m).pos).ne'),?_⟩
  exact fun h => Nat.Prime.not_coprime_iff_dvd.mpr ⟨l,hl,hd,h⟩ (coprime Q m)

theorem unmasked {Q m l : ℕ} (hl : l ∈ Q.primesLE) (hd : ¬l ∣ m) :
    l ∣ T Q m ∧ w Q m ≡ 1 [MOD l] := by
  have h : l ∣ T Q m := dvd_prod_of_mem (fun i => i)
    (show l ∈ others Q m from mem_filter.mpr ⟨hl,hd⟩)
  exact ⟨h,(Nat.ModEq.pow_totient (coprime Q m)).of_dvd h⟩

theorem step_unit {Q m p l : ℕ} (hm : 1 ≤ m) (hp : p.Prime) (hbig : Q < p)
    (hl : l ∈ Q.primesLE) : ¬ l ∣ slope Q m p := by
  obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp hl
  have hn : ¬l ∣ p := fun h =>
    (hpr.ne_one ((hp.eq_one_or_self_of_dvd l h).resolve_right (hle.trans_lt hbig).ne))
  rw [slope,hpr.dvd_mul,or_iff_right hn]
  by_cases hd : l ∣ m
  · have h₁ := (masked (Q:=Q) hpr hd).2
    have h₂ : ¬l ∣ m-1 := by
      intro hh
      have hv : l ∣ (m-1)+1 := by rwa [Nat.sub_add_cancel hm]
      exact hpr.not_dvd_one ((Nat.dvd_add_right hh).mp hv)
    rw [Nat.dvd_add_right (dvd_mul_of_dvd_right hd (w Q m)),hpr.dvd_mul]
    exact not_or.mpr ⟨h₁,h₂⟩
  · obtain ⟨ht,hw⟩ := unmasked hl hd
    have hn' : ¬l ∣ w Q m := fun h => hpr.not_dvd_one ((hw.dvd_iff (dvd_refl _)).mp h)
    rw [Nat.dvd_add_left (dvd_mul_of_dvd_left ht (m-1)),hpr.dvd_mul]
    exact not_or.mpr ⟨hn',hd⟩

theorem step_coprime {Q m p : ℕ} (hm : 1 ≤ m) (hp : p.Prime) (hbig : Q < p)
    (q : ℕ) (hq : q ∈ Icc 1 Q) : (slope Q m p).Coprime q := by
  by_contra h
  obtain ⟨l,hl,h₁,h₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  exact step_unit hm hp hbig (Nat.mem_primesLE.mpr
    ⟨(Nat.le_of_dvd (mem_Icc.mp hq).1 h₂).trans (mem_Icc.mp hq).2,hl⟩) h₁

theorem formula (Q : ℕ) {m p j k i r u : ℕ} (hm : 1 ≤ m)
    (hr : r = j + m*i) (hk : k = u + p*i) :
    slope Q m p * i + start Q m p j k =
    w Q m * (p*r) + T Q m * (u + m*(p*i)) := by
  rw [slope,start,hr,hk]
  have he : T Q m * (p*i) * ((m-1)+1) = T Q m * (p*i) * m := by rw [Nat.sub_add_cancel hm]
  calc
    _ = w Q m * (p*(j+m*i)) + T Q m * u + T Q m * (p*i) * ((m-1)+1) := by ring
    _ = _ := by rw [he]; ring

theorem at_masked {Q m l a u x : ℕ} (hl : l.Prime) (hd : l ∣ m) (hu : ¬l ∣ u) :
    ¬l ∣ w Q m * a + T Q m * (u + m*x) := by
  obtain ⟨hw,ht⟩ := masked (Q:=Q) hl hd
  rw [Nat.dvd_add_right (dvd_mul_of_dvd_left hw a),hl.dvd_mul,
    Nat.dvd_add_left (dvd_mul_of_dvd_left hd x)]
  exact not_or.mpr ⟨ht,hu⟩

theorem at_unmasked {Q m l a u x : ℕ} (hl : l ∈ Q.primesLE) (hd : ¬l ∣ m) :
    w Q m * a + T Q m * (u + m*x) ≡ a [MOD l] := by
  obtain ⟨ht,hw⟩ := unmasked hl hd
  simpa only [one_mul,add_zero] using (hw.mul_right a).add
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left ht (u + m*x)))

end
end ClassLift

/-!
# One row of the semiprime count, including arbitrary masks on the quotient
-/
namespace ClassRow
open Finset Real PrimeFamilies ClassLift SquareSieve MaskedTarget PeriodicSieve
open scoped Classical
noncomputable section

def valid (N z m : ℕ) (S : Finset ℕ) (a : ℕ) : Prop :=
  (∀ l ∈ z.primesLE, ¬l ∣ a) ∧
  ∃ u : ℕ, a+m*u=N ∧ ∀ l ∈ z.primesLE, l ∣ u → l ∈ S ∧ ¬l ∣ m

theorem passes_lift {N z m M a u x : ℕ} {S : Finset ℕ}
    (hM : Auxiliary N z (m.primeFactors ∪ S) M) (hz : 1 ≤ z) (hm : 1 ≤ m)
    (ha : ∀ l ∈ z.primesLE, ¬l ∣ a)
    (he : a+m*u=N) (hu : ∀ l ∈ z.primesLE, l ∣ u → l ∈ S ∧ ¬l ∣ m)
    (l : ℕ) (hl : l ∈ z.primesLE) :
    ¬l ∣ w (z^2) m * a + T (z^2) m * (u + m*x) ∧
    ¬w (z^2) m * a + T (z^2) m * (u + m*x) ≡ M [MOD l] := by
  have hpr := (Nat.mem_primesLE.mp hl).2
  have h0 : l ∈ (z^2).primesLE := PrimeWindow.nested (le_self_pow₀ hz (by decide)) hl
  by_cases hd : l ∣ m
  · have hn := at_masked (Q:=z^2) (a:=a) (x:=x) hpr hd (fun h => (hu l hl h).2 hd)
    have hlm := hM.vanish l (mem_union_left S
      (Nat.mem_primeFactors.mpr ⟨hpr,hd,by omega⟩))
    exact ⟨hn,fun hh => hn ((hh.dvd_iff (dvd_refl _)).mpr hlm)⟩
  · have heq := at_unmasked (a:=a) (u:=u) (x:=x) h0 hd
    have hn := ha l hl
    refine ⟨fun h => hn ((heq.dvd_iff (dvd_refl _)).mp h),?_⟩
    intro h
    have h' := heq.symm.trans h
    by_cases hS : l ∈ m.primeFactors ∪ S
    · exact hn ((h'.dvd_iff (dvd_refl _)).mpr (hM.vanish _ hS))
    · have hN := h'.trans (hM.same l hl hS)
      rw [← he,Nat.modEq_iff_dvd' (Nat.le_add_right _ _),Nat.add_sub_cancel_left] at hN
      exact hS (mem_union_right _ (hu _ hl ((hpr.dvd_mul.mp hN).resolve_left hd)).1)

theorem quotient {N m p r u j : ℕ} (hm : 1 ≤ m) (hp : 0 < p)
    (he : p*r+m*u=N) (hj : r % m=j) :
    r = j+m*(r/m) ∧ (N-p*j)/m = u+p*(r/m) ∧ r/m ∈ range (N/(p*m)+1) := by
  have hr : r = j + m*(r/m) := by rw [← hj,Nat.mod_add_div]
  have hN : N = p*j + m*(u+p*(r/m)) := by
    calc
      _ = p*r+m*u := he.symm
      _ = _ := by nth_rw 1 [hr]; ring
  refine ⟨hr,?_,mem_range.mpr ?_⟩
  · rw [hN,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ hm]
  · rw [← Nat.div_div_eq_div_mul]
    have hl : r ≤ N/p := by
      exact (Nat.le_div_iff_mul_le hp).mpr (by rw [mul_comm]; omega)
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hl)

end
end ClassRow

/-!
# Local Euler factors and the range of the two sieve levels
-/
namespace ClassParameters
open Finset Real Filter ProfileDivisors ProfileTransfer MaskCapacity PrimeFamilies
  EulerBounds MarkedUniform SemiprimeReduction PairedAsymptotic
open scoped Classical
noncomputable section

def P (N : ℕ) := E N.primeFactors

theorem one (N : ℕ) : 1 ≤ P N := E_ge (good.factors N)
theorem pos (N : ℕ) : 0 < P N := zero_lt_one.trans_le (one N)

theorem mono {s t : Finset ℕ} (ht : good t) (h : s ⊆ t) : E s ≤ E t :=
  prod_le_prod_of_subset_of_one_le₀ h
    (fun p hp => zero_le_one.trans (factor_ge (ht p (h hp)))) (fun p hp _ => factor_ge (ht p hp))

theorem union {s t : Finset ℕ} (hs : good s) (ht : good t) :
    E (s ∪ t) ≤ E s * E t := by
  have h : E (s ∪ t) * E (s ∩ t) = E s * E t := prod_union_inter
  exact (le_mul_of_one_le_right (zero_le_one.trans (E_ge (hs.union ht)))
    (E_ge (hs.sub inter_subset_left))).trans_eq h

theorem totient {m : ℕ} (hm : 1 ≤ m) : P m / m = (m.totient:ℝ)⁻¹ := by
  have he : (m.totient:ℝ) * ∏ p ∈ m.primeFactors, (p:ℝ) =
      m * ∏ p ∈ m.primeFactors, ((p:ℝ) - 1) := by
    have h := congrArg (Nat.cast (R:=ℝ)) (Nat.totient_mul_prod_primeFactors m)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_prod,Nat.cast_prod] at h
    refine h.trans ?_
    congr 1
    apply prod_congr rfl
    intro p hp
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le,Nat.cast_one]
  have hpos : 0 < ∏ p ∈ m.primeFactors, ((p:ℝ) - 1) := by
    refine prod_pos (fun p hp => sub_pos.mpr ?_)
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  have ht := Nat.totient_pos.mpr hm
  unfold P E factor
  rw [prod_div_distrib]
  field_simp
  linarith only [he]

theorem levels :
    ∀ᶠ N : ℕ in atTop, 1 ≤ levelZ N ∧ levelZ N ^ 2 ≤ level N ∧
      (Real.log N)^5 ≤ (level N:ℝ) ∧ Real.log N ≤
      1152 * Real.log (Real.log N) * Real.log (small N) := by
  filter_upwards [ProfileSquares.asymptotics,MaskedTarget.mass_uniform] with N h hz
  obtain ⟨hn,hl,hll,hc,_⟩ := h
  have hg := Real.log_natCast_nonneg N
  have ht := zero_lt_one.trans_le hll
  have h₁ : (levelZ N ^ 2:ℝ) ≤ Real.exp (Real.log N / 16) := by
    unfold levelZ ExplicitCertificates.cutoff
    rw [Nat.cast_pow,← pow_mul]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.exp_pos _).le) _).trans_eq ?_
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  have h₂ : (Real.log N)^5 ≤ (level N:ℝ) := by
    have hb : 2 ≤ Real.exp (Real.log N / 16) :=
      (show (2:ℝ) ≤ Real.log N / 16 + 1 by linarith).trans (Real.add_one_le_exp _)
    have he := (PrimeBand.log_floor hb).1
    rw [Real.log_exp] at he
    apply (Real.log_le_log_iff (by positivity) (Nat.cast_pos.mpr (positives hll).1)).mp
    rw [Real.log_pow]
    norm_num
    unfold level
    linarith
  have hy : 2 ≤ Real.log N / (576 * Real.log (Real.log N)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h' := (PrimeBand.log_floor ((show (2:ℝ) ≤ Real.log N / (576 * Real.log (Real.log N)) + 1 by
    linarith).trans (Real.add_one_le_exp _))).1
  rw [Real.log_exp] at h'
  refine ⟨hz.1,Nat.le_floor (by rw [Nat.cast_pow]; exact h₁),h₂,?_⟩
  have hv : Real.log N / (576 * Real.log (Real.log N)) ≤ 2 * Real.log (small N) := by
    unfold small
    linarith only [h',hy]
  linarith only [(div_le_iff₀ (by positivity)).mp hv]

theorem range_bound {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, (level N:ℝ) ≤ lower (C+1) N ∧
      (level N:ℝ) ≤ Real.sqrt N ∧ (level N:ℝ) ≥ 1 := by
  filter_upwards [ProfileSquares.asymptotics,scale_bound (C+1)] with N h hb
  have hn := h.1
  have hx : (1:ℝ) ≤ level N := by exact_mod_cast (positives h.2.2.1).1
  have hw := level_power hn
  exact ⟨(le_self_pow₀ hx (by decide : 4 ≠ 0)).trans
    (wide_cut (show 0 ≤ C+1 by positivity) h.2.1 hw hb),
    (le_self_pow₀ hx (by decide : 8 ≠ 0)).trans hw,hx⟩

theorem overhead :
    ∀ᶠ N : ℕ in atTop, ∀ m : ℕ, 1 ≤ m → m ≤ level N →
      Real.sqrt N * ((levelZ N ^ 2:ℕ):ℝ)^4 ≤ base N / m := by
  filter_upwards [levels,ProfileSquares.asymptotics] with N h ht
  intro m hm hle
  obtain ⟨_,hq,hw,_⟩ := h
  obtain ⟨hn,hl,hll,_⟩ := ht
  have hx : (1:ℝ) ≤ level N := by exact_mod_cast hm.trans hle
  have hp := zero_lt_one.trans_le hl
  have h₁ : (Real.log N)^3 ≤ (level N:ℝ)^3 := by
    exact pow_le_pow_left₀ hp.le ((le_self_pow₀ hl (by decide : 5 ≠ 0)).trans hw) 3
  rw [le_div_iff₀ (by positivity),base,le_div_iff₀ (by positivity)]
  calc
    _ ≤ Real.sqrt N * (level N:ℝ)^4 * level N * (level N:ℝ)^3 := by gcongr
    _ = Real.sqrt N * (level N:ℝ)^8 := by ring
    _ ≤ Real.sqrt N * Real.sqrt N :=
      mul_le_mul_of_nonneg_left (level_power hn) (Real.sqrt_nonneg _)
    _ ≤ N * Real.log (Real.log N) := by
      rw [Real.mul_self_sqrt (by positivity)]
      exact le_mul_of_one_le_right (by positivity) hll

end
end ClassParameters

/-!
# Pulling the quadratic weight back to the original swap

On the progression n ≡ N mod m, the new integer tests (N-n)/m at primes dividing m.
All character tests still use the actual n and the original sets.
-/
namespace SliceKernel
open Finset Real Filter PrimeFamilies ClassLift ClassRow MaskedTarget PeriodicSieve
  SieveDiagonal SquareSieve CharacterTransfer SwapAveraging SemiprimeReduction
open scoped Classical
noncomputable section

def lift (N Q m n : ℕ) :=
  w Q m * n + T Q m * ((N-n)/m + m*(n/m))

def weighted {Q : ℕ} (N m : ℕ) (k : Kernel Q) (n : ℕ) :=
  if m ∣ N-n then k.weight (lift N Q m n) else 0

theorem nonneg {Q : ℕ} (N m : ℕ) (k : Kernel Q) (n : ℕ) : 0 ≤ weighted N m k n := by
  unfold weighted
  split
  · exact k.positive _
  · exact le_rfl

theorem majorant {N z m M n : ℕ} {S : Finset ℕ}
    (hM : Auxiliary N z (m.primeFactors ∪ S) M) (hz : 1 ≤ z) (hm : 1 ≤ m)
    (c : Coeff z) (hn : valid N z m S n) :
    weighted N m (c.kernel M) n = 1 := by
  obtain ⟨ha,u,he,hu⟩ := hn
  have hx : N-n = m*u := by omega
  rw [weighted,ite_eq_left (show m ∣ N-n by rw [hx]; exact dvd_mul_right _ _),
    lift,hx,Nat.mul_div_cancel_left _ hm]
  exact ClassProgression.survives c (passes_lift hM hz hm ha he hu)

theorem divide {q m n r : ℕ} (h : n ≡ r [MOD m*q]) : n/m ≡ r/m [MOD q] := by
  change n/m % q = r/m % q
  rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self r,show n % (m*q)=r % (m*q) from h]

theorem periodic_lift {N Q q m n r : ℕ} (hn : n ≤ N) (hr : r ≤ N)
    (h : n ≡ r [MOD m*q]) : lift N Q m n ≡ lift N Q m r [MOD q] := by
  exact ((h.of_dvd (dvd_mul_left q m)).mul_left (w Q m)).add
    (((divide (Nat.ModEq.sub_left hn hr h)).add ((divide h).mul_left m)).mul_left (T Q m))

def component {Q : ℕ} (N m : ℕ) (k : Kernel Q) (q n : ℕ) : ℝ :=
  let r := n % (m*q)
  if m ∣ N-r then k.term q (lift N Q m r) else 0

theorem periodic {Q : ℕ} (N m : ℕ) (k : Kernel Q) (q : ℕ) :
    PeriodicAt (m*q) (component N m k q) := by
  intro n r h
  unfold component
  rw [show n % (m*q)=r % (m*q) from h]

theorem bounded {Q : ℕ} (N m : ℕ) (k : Kernel Q) {q : ℕ} (hq : q ∈ Icc 1 Q)
    (n : ℕ) : |component N m k q n| ≤ (Q:ℝ)^2 := by
  dsimp [component]
  split
  · exact k.bound q hq _
  · simp

theorem expansion {N Q n : ℕ} (m : ℕ) (k : Kernel Q) (hn : n ≤ N) :
    weighted N m k n = ∑ q ∈ Icc 1 Q, component N m k q n := by
  have hv (q : ℕ) (hq : q ∈ Icc 1 Q) : component N m k q n =
      if m ∣ N-n then k.term q (lift N Q m n) else 0 := by
    have h := Nat.mod_modEq n (m*q)
    have hr := (Nat.mod_le n (m*q)).trans hn
    have hd := (Nat.ModEq.sub_left hr hn h).dvd_iff (dvd_mul_right m q)
    dsimp only [component]
    simp only [hd,k.periodic q hq _ _ (periodic_lift (Q:=Q) hr hn h)]
  rw [sum_congr rfl hv,weighted]
  split <;> simp_all [Kernel.weight]

theorem transfer {N m Q : ℕ} {C : ℝ} {D A : Finset ℕ} (k : Kernel Q)
    (hs : Shape N D A) (ht : Tests C N D A) (hm : 1 ≤ m)
    (hQ : (m:ℝ)*Q ≤ Real.sqrt N) :
    (∑ d ∈ D, weighted N m k d) ≤ (∑ a ∈ A, weighted N m k a) +
      (m:ℝ)*(Q:ℝ)^4 * (tolerance C N + 1) := by
  have h (q : ℕ) (hq : q ∈ Icc 1 Q) :
      (∑ d ∈ D, component N m k q d) - (∑ a ∈ A, component N m k q a) ≤
        ((m:ℝ)*Q) * ((tolerance C N+1)*(Q:ℝ)^2) := by
    have h₁ : ((m*q:ℕ):ℝ) ≤ (m:ℝ)*Q := by rw [Nat.cast_mul]; have := (mem_Icc.mp hq).2; gcongr
    have ht' : 0 ≤ tolerance C N + 1 := by
      have := Real.log_natCast_nonneg N
      unfold tolerance
      positivity
    exact (component_transfer hs ht (Nat.mul_pos hm (mem_Icc.mp hq).1) (h₁.trans hQ)
      (periodic N m k q) (bounded N m k hq)).trans (mul_le_mul_of_nonneg_right h₁ (by positivity))
  rw [sum_congr (s₁:=D) rfl (fun d hd => expansion m k (hs.1 d hd).2.le),
    sum_congr (s₁:=A) rfl (fun a ha => expansion m k (hs.2.1 a ha).2.1.le),
    sum_comm,sum_comm (s:=A),← sub_le_iff_le_add',← sum_sub_distrib]
  refine (sum_le_sum h).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  ring

end
end SliceKernel

/-!
# The transformed weight on semiprimes, with its affine shift made explicit
-/
namespace SliceRows
open Finset Real Filter ClassLift SliceKernel PeriodicSieve PrimeBand
  SemiprimeReduction WeightedCore ProfileTransfer
open scoped Classical
noncomputable section

def cutoff {Q : ℕ} (N m : ℕ) (k : Kernel Q) (a : ℕ) :=
  if a < N then weighted N m k a else 0

def rowSet (N m p : ℕ) :=
  (range (N/p+1)).filter fun r => p*r < N ∧ m ∣ N-p*r

theorem coordinate (Q : ℕ) {N p m j r : ℕ} (hm : 1 ≤ m) (hp : p.Prime)
    (hr : r ∈ rowSet N m p) (hj : r % m=j) :
    SliceKernel.lift N Q m (p*r) = slope Q m p * (r/m) +
      (start Q m p j ((N-p*j)/m) + T Q m * (m*(p*j/m))) := by
  obtain ⟨_,hl,hd⟩ := mem_filter.mp hr
  let u := (N-p*r)/m
  have he : p*r+m*u=N := by rw [show m*u = _ from Nat.mul_div_cancel' hd,Nat.add_sub_of_le hl.le]
  obtain ⟨ha,hb,_⟩ := ClassRow.quotient hm hp.pos he hj
  have he' : p*r/m = p*j/m + p*(r/m) := by
    have hv : p*r = p*j+m*(p*(r/m)) := by nth_rw 1 [ha]; ring
    nth_rw 1 [hv]
    exact Nat.add_mul_div_left _ _ hm
  rw [← add_assoc,formula Q hm ha hb,SliceKernel.lift,he']
  unfold u
  ring

theorem row {N m Q p : ℕ} (k : Kernel Q)
    (hm : 1 ≤ m) (hp : p.Prime) (hmp : m < p) (hbig : Q < p) :
    (∑ r ∈ range (N/p+1), cutoff N m k (p*r)) ≤
      ((N/(p*m)+1:ℕ):ℝ) * k.energy + (Q:ℝ)^4 := by
  let R := N/(p*m)+1
  let S := rowSet N m p
  have hex : ∃ j : ℕ, ∀ r ∈ S, r % m = j := by
    rcases eq_empty_or_nonempty S with h|⟨s,hs⟩
    · exact ⟨0,by simp [h]⟩
    have h (t : ℕ) (ht : t ∈ S) : p*t ≡ N [MOD m] := by
      obtain ⟨_,hl,hd⟩ := mem_filter.mp ht
      exact (Nat.modEq_iff_dvd' hl.le).mpr hd
    have hc := hp.coprime_iff_not_dvd.mpr (fun hd => hmp.not_ge (Nat.le_of_dvd hm hd))
    exact ⟨s % m,fun r hr => Nat.ModEq.cancel_left_of_coprime hc.symm
      ((h r hr).trans (h s hs).symm)⟩
  obtain ⟨j,hj⟩ := hex
  let t := start Q m p j ((N-p*j)/m) + T Q m * (m*(p*j/m))
  let F (i : ℕ) := k.weight (slope Q m p * i + t)
  have hi : Set.InjOn (fun r => r/m) (S : Set ℕ) := by
    intro r hr s hs he
    change r/m = s/m at he
    calc
      r = r % m + m*(r/m) := (Nat.mod_add_div r m).symm
      _ = s := by rw [hj _ hr,← hj _ hs,he,Nat.mod_add_div]
  have hmap : S.image (fun r => r/m) ⊆ range R := by
    apply image_subset_iff.mpr
    intro r hr
    have h₁ : r ≤ N/p := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hr).1)
    unfold R; rw [← Nat.div_div_eq_div_mul]
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right h₁))
  have heq : (∑ r ∈ range (N/p+1), cutoff N m k (p*r)) =
      ∑ r ∈ S, k.weight (SliceKernel.lift N Q m (p*r)) := by
    unfold S rowSet
    rw [sum_filter]
    apply sum_congr rfl
    intro r _
    unfold cutoff weighted
    split_ifs <;> first | rfl | tauto
  rw [heq]
  have h := sum_le_sum_of_injOn (fun r => r/m)
    (f:=fun r => k.weight (SliceKernel.lift N Q m (p*r))) (g:=F) hi hmap
    (fun r hr => (congrArg k.weight (coordinate Q hm hp hr (hj r hr))).le)
    (fun _ _ _ => k.positive _)
  exact h.trans (ClassProgression.progression _ _ _ R (step_coprime hm hp hbig))

theorem sum_rows {C E : ℝ} {N Q m : ℕ} {A : Finset ℕ}
    (hm : 1 ≤ m)
    (hmp : (m:ℝ) ≤ lower (C+1) N) (hq : ((Q:ℕ):ℝ) ≤ lower (C+1) N)
    (hmN : (m:ℝ) ≤ Real.sqrt N)
    (hl : 1 ≤ Real.log N) (hlog : Real.log N/3 ≤ Real.log (lower (C+1) N))
    (ha : ∀ a ∈ A, a < N) (k : Kernel Q)
    (hE : 0 ≤ E) (he : k.energy ≤ E) :
    (∑ a ∈ balanced C N A, weighted N m k a) ≤
      (6*(N:ℝ)/Real.log N)*E*PrimeBand.weight (lower (C+1) N) (Real.sqrt N) / m +
      Real.sqrt N*((Q:ℕ):ℝ)^4 := by
  let B := band (lower (C+1) N) (Real.sqrt N)
  have hy : 0 < lower (C+1) N := lt_of_lt_of_le (by positivity) hmp
  have hcov (a : ℕ) (h : a ∈ balanced C N A) :
      ∃ p r : ℕ, p.Prime ∧ p ≤ r ∧ p*r=a ∧ lower (C+1) N < p ∧ a ≤ N := by
    obtain ⟨ha',p,r,hp,_,hle,rfl,hlo,_⟩ := mem_core.mp h
    exact ⟨p,r,hp,hle,rfl,hlo,(ha _ ha').le⟩
  have hx := cover hy hcov (cutoff N m k) (by
    intro a; unfold cutoff; split; exact SliceKernel.nonneg _ _ _ _; exact le_rfl)
  rw [sum_congr (s₁:=balanced C N A) rfl (g:=fun a => weighted N m k a)
    (fun a h => show cutoff N m k a = _ from ite_eq_left (ha a (mem_core.mp h).1))] at hx
  refine hx.trans ?_
  have row (p : ℕ) (hp : p ∈ B) :
      (∑ r ∈ range (N/p+1), cutoff N m k (p*r)) ≤
        ((6*(N:ℝ)/Real.log N)*E/m)*(Real.log p/p) + ((Q:ℕ):ℝ)^4 := by
    obtain ⟨hlo,hup,hpr⟩ := (mem_band hy.le (Real.sqrt_nonneg _)).mp hp
    have h₁ : m < p := by exact_mod_cast hmp.trans_lt hlo
    have h₂ : Q < p := by exact_mod_cast hq.trans_lt hlo
    refine (SliceRows.row k hm hpr h₁ h₂).trans (add_le_add_left ?_ _)
    have hpos : (0:ℝ) < p := hy.trans hlo
    have hR : ((N/(p*m)+1:ℕ):ℝ) ≤ 2*N/(p*(m:ℝ)) := by
      have hpm : (p:ℝ)*m ≤ N := (mul_le_mul hup hmN (by positivity)
        (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (by positivity))
      have hh : (1:ℝ) ≤ (N:ℝ)/(p*(m:ℝ)) := (one_le_div (by positivity)).mpr hpm
      have hv := Nat.cast_div_le (α:=ℝ) (m:=N) (n:=p*m)
      rw [Nat.cast_mul] at hv
      rw [Nat.cast_add,Nat.cast_one,mul_div_assoc]
      linarith only [hh,hv]
    refine ((mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hR hE)).trans ?_
    have hpL := hlog.trans (Real.log_le_log hy hlo.le)
    have := zero_lt_one.trans_le hl
    rw [show (6*(N:ℝ)/Real.log N)*E/m*(Real.log p/p) =
      (6*(N:ℝ)/Real.log N*(Real.log p/p)/m)*E by ring]
    apply mul_le_mul_of_nonneg_right _ hE
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hpL (Nat.cast_nonneg (α:=ℝ) N)]
  refine (sum_le_sum row).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,div_mul_eq_mul_div]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (band_size (y:=lower (C+1) N)
    (Real.sqrt_nonneg _)) (by positivity))

end
end SliceRows

/-!
# The subset of balanced semiprimes in a single class
-/
namespace ClassBand
open Finset Real Filter PrimeFamilies ClassRow SquareSieve MaskedTarget PeriodicSieve
  WeightedCore SemiprimeReduction PrimeBand ProfileTransfer
open scoped Classical
noncomputable section

def group (C : ℝ) (N z m : ℕ) (S A : Finset ℕ) :=
  (balanced C N A).filter (valid N z m S)

end
end ClassBand

/-!
# Uniform upper bound with the exact reciprocal totient of the divided part
-/
namespace ClassCapacity
open Finset Filter Real PrimeFamilies SieveDiagonal MaskedTarget MaskCapacity
  EulerBounds SemiprimeReduction ClassParameters ClassBand MarkedUniform
  ProfileDivisors ProfileTransfer
open scoped Classical
noncomputable section

def coeff (C : ℝ) := 6 * 2097152 * (2*(C+1)+12) + 1

theorem coeff_pos {C : ℝ} (hc : 0 ≤ C) : 0 < coeff C := by unfold coeff; positivity

theorem factor_bound {N z M m : ℕ} {S : Finset ℕ} (hs : good S)
    (hM : Auxiliary N z (m.primeFactors ∪ S) M) :
    P M ≤ P N * (P m * E S) := by
  unfold P
  rw [hM.factors]
  refine (ClassParameters.union (good.factors _) ((good.factors m).union hs)).trans ?_
  exact mul_le_mul_of_nonneg_left (ClassParameters.union (good.factors _) hs)
    (zero_le_one.trans (E_ge (good.factors _)))

theorem weighted_capacity {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ hz : 1 ≤ levelZ N, ∀ m : ℕ, 1 ≤ m → m ≤ level N →
    ∀ S : Finset ℕ, good S → ∀ M : ℕ, ∀ hM : Auxiliary N (levelZ N) (m.primeFactors ∪ S) M,
    ∀ A : Finset ℕ, (∀ a ∈ A, a < N) →
    (∑ a ∈ balanced C N A, SliceKernel.weighted N m ((coeffs hM.even hz).kernel M) a) ≤
      coeff C * base N * P N * E S * (m.totient:ℝ)⁻¹ := by
  obtain ⟨K,_,hband⟩ := PrimeBand.weight_bounds
  filter_upwards [ProfileSquares.asymptotics,eventually_gt_atTop 1,levels,range_bound hC,
    CapacityUpper.lower_wide (C+1), (CapacityUpper.lower_grows (C+1)).eventually (eventually_ge_atTop K),
    mass_uniform,ClassParameters.overhead] with N h hn hv hr hwide hy hmass htail
  intro hz m hm hle S hs M hM A ha
  have hl := h.2.1
  have hll := h.2.2.1
  have hN : (1:ℝ) < N := by exact_mod_cast hn
  have hl' := zero_lt_one.trans_le hl
  have hb := base_nonneg hl
  have hp := pos N
  have hp' := pos m
  have hS := E_ge hs
  have h₁ : (m:ℝ) ≤ level N := Nat.cast_le.mpr hle
  have h₂ : ((levelZ N ^ 2:ℕ):ℝ) ≤ level N := Nat.cast_le.mpr hv.2.1
  let B := P N * (P m * E S)
  have hge : 1 ≤ B := one_le_mul_of_one_le_of_one_le (one N)
    (one_le_mul_of_one_le_of_one_le (one m) hS)
  have hpos := zero_lt_one.trans_le hge
  have hE : ((coeffs hM.even hz).kernel M).energy ≤ 2097152 * B / (Real.log N)^2 := by
    refine (FiniteEnergy.Diagonal.bound (diagonal hM.even hz)).trans ?_
    have hm' := SieveFamily.total_pos hM.even hz
    rw [diagonal_mass,div_le_div_iff₀ hm' (sq_pos_of_pos hl'),one_mul]
    refine (hmass.2 M (h.1.trans hM.ge) hM.even).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (factor_bound hs hM) (by norm_num)) hm'.le
  have h₃ := SliceRows.sum_rows hm (h₁.trans hr.1) (h₂.trans hr.1)
    (h₁.trans hr.2.1) hl hwide ha ((coeffs hM.even hz).kernel M) (by positivity) hE
  have hw := (hband _ hy _ (price (show 0 ≤ C+1 by positivity) hl hN.le).1).2
  rw [CapacityUpper.log_lower hN,Real.log_sqrt (Nat.cast_nonneg _)] at hw
  have hweight : PrimeBand.weight (lower (C+1) N) (Real.sqrt N) ≤
      (2*(C+1)+12) * Real.log (Real.log N) := by linarith
  have htail' := (htail m hm hle).trans
    (le_mul_of_one_le_right (div_nonneg hb (Nat.cast_nonneg _)) hge)
  refine h₃.trans ((add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hweight (by positivity)) (Nat.cast_nonneg _)) htail').trans_eq ?_)
  rw [← ClassParameters.totient hm]
  unfold B base coeff
  field_simp

theorem capacity {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ m : ℕ, 1 ≤ m → m ≤ level N →
    ∀ S : Finset ℕ, good S → ∀ A : Finset ℕ, (∀ a ∈ A, a < N) →
    ((group C N (levelZ N) m S A).card:ℝ) ≤
      coeff C * base N * P N * E S * (m.totient:ℝ)⁻¹ := by
  filter_upwards [weighted_capacity hC,levels,eventually_ge_atTop 1] with N h hv hn
  intro he m hm hle S hs A ha
  obtain ⟨M,hM⟩ := build hn he (levelZ N) ((good.factors m).union hs)
  let U := group C N (levelZ N) m S A
  let k := (coeffs hM.even hv.1).kernel M
  have h₁ (a : ℕ) (ha' : a ∈ U) : (1:ℝ) ≤ SliceKernel.weighted N m k a :=
    (SliceKernel.majorant hM hv.1 hm _ (mem_filter.mp ha').2).symm.le
  have h₂ : U ⊆ balanced C N A := filter_subset _ _
  have h₃ := (sum_le_sum h₁).trans
    (sum_le_sum_of_subset_of_nonneg h₂ (fun _ _ _ => SliceKernel.nonneg _ _ _ _))
  rw [sum_const,nsmul_eq_mul,mul_one] at h₃
  exact h₃.trans (h hv.1 m hm hle S hs M hM A ha)

end
end ClassCapacity

/-!
# Specialization to the entire small-prime part of a reflected integer
-/
namespace ClassProfile
open Finset Real Filter MarkedUniform ClassParameters MaskCapacity ProfileDivisors
  ProfileTransfer EulerBounds PrimeFamilies PairedAsymptotic
open scoped Classical
noncomputable section

def gap (N : ℕ) := (levelZ N).primesLE \ (small N).primesLE
def bucket (C : ℝ) (N m : ℕ) (A : Finset ℕ) :=
  (balanced C N A).filter fun a => part N (N-a) = m
def price (C : ℝ) := 36864 * ClassCapacity.coeff C

theorem price_pos {C : ℝ} (hc : 0 ≤ C) : 0 < price C :=
  mul_pos (by norm_num) (ClassCapacity.coeff_pos hc)

theorem gap_good (N : ℕ) : good (gap N) :=
  fun _ h => (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp h).1).2

theorem gap_cost : ∀ᶠ N : ℕ in atTop, E (gap N) ≤ 36864 * Real.log (Real.log N) := by
  filter_upwards [levels,ProfileSquares.asymptotics,LogWindow.small_cost] with N hv h hs
  have hll := h.2.2.1
  have hp := zero_lt_one.trans_le h.2.1
  have hy := hv.2.2.2
  by_cases hle : small N ≤ levelZ N
  · have hi := PrimeWindow.nested hle
    have he : E (gap N) * E (small N).primesLE = E (levelZ N).primesLE :=
      prod_sdiff hi
    have ht := (hy.trans (mul_le_mul_of_nonneg_left (EulerBounds.lower (positives hll).2)
      (by positivity)))
    have hpos := zero_lt_one.trans_le (E_ge (gap_good N))
    have hbound := hs (levelZ N).primesLE (Subset.refl _)
    apply le_of_mul_le_mul_right _ hp
    have hz := mul_le_mul_of_nonneg_left ht hpos.le
    have h₁ := mul_le_mul_of_nonneg_left (he.le.trans hbound)
      (show 0 ≤ 1152 * Real.log (Real.log N) by positivity)
    linarith only [hz,h₁]
  · have hg : gap N = ∅ := sdiff_eq_empty_iff_subset.mpr (PrimeWindow.nested (le_of_not_ge hle))
    rw [hg,E,prod_empty]
    linarith

theorem exact_part {N x m u : ℕ} (hn : 1 ≤ N) (hx : 0 < x) (hx' : x ≤ N)
    (he : part N x = m) (hu : x = m*u) :
    ∀ l ∈ (levelZ N).primesLE, l ∣ u → l ∈ gap N ∧ ¬l ∣ m := by
  intro l hl hd
  have hp := (Nat.mem_primesLE.mp hl).2
  have hm := part_pos N hx
  rw [he] at hm
  have hs : m.primeFactors ⊆ (small N).primesLE := he ▸ supported hn
  have ht : l ∉ (small N).primesLE := by
    intro h
    have hsub : (m*l).primeFactors ⊆ (small N).primesLE := by
      rw [Nat.primeFactors_mul hm.ne' hp.ne_zero,hp.primeFactors]
      exact union_subset hs (singleton_subset_iff.mpr h)
    have hdl := (detects hx hx' hsub).mpr
      (show m*l ∣ x by rw [hu]; exact Nat.mul_dvd_mul_left _ hd)
    rw [he] at hdl
    have hle := Nat.le_of_dvd hm hdl
    exact (lt_mul_of_one_lt_right hm hp.one_lt).not_ge hle
  exact ⟨Finset.mem_sdiff.mpr ⟨hl,ht⟩,
    fun h => ht (hs (Nat.mem_primeFactors.mpr ⟨hp,h,hm.ne'⟩))⟩

theorem avoids {C : ℝ} {N a : ℕ} {A : Finset ℕ}
    (h : (level N:ℝ) ≤ SemiprimeReduction.lower (C+1) N) (ha : a ∈ balanced C N A)
    {l : ℕ} (hp : l.Prime) (hl : l ≤ level N) : ¬l ∣ a := by
  obtain ⟨_,p,r,hp',hr,hpr,rfl,hu,_⟩ := SemiprimeReduction.mem_core.mp ha
  have h₀ : level N < p := by exact_mod_cast h.trans_lt hu
  have hle := hl.trans_lt h₀
  intro hd
  rcases hp.dvd_mul.mp hd with hd|hd
  · exact hp.ne_one ((hp'.eq_one_or_self_of_dvd _ hd).resolve_right hle.ne)
  · exact hp.ne_one ((hr.eq_one_or_self_of_dvd _ hd).resolve_right (hle.trans_le hpr).ne)

theorem coprime {C : ℝ} {N m a : ℕ} {A : Finset ℕ}
    (h : (level N:ℝ) ≤ SemiprimeReduction.lower (C+1) N)
    (ha : a ∈ bucket C N m A) (ha' : a < N) (hm : m ≤ level N) : m.Coprime N := by
  obtain ⟨hab,he⟩ := mem_filter.mp ha
  have hd := part_dvd N (N-a)
  rw [he] at hd
  by_contra hn
  obtain ⟨l,hp,h₁,h₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  have hpos := part_pos N (Nat.sub_pos_of_lt ha')
  rw [he] at hpos
  have hv : l ∣ (N-a)+a := by rwa [Nat.sub_add_cancel ha'.le]
  exact avoids h hab hp ((Nat.le_of_dvd hpos h₁).trans hm)
    ((Nat.dvd_add_right (h₁.trans hd)).mp hv)

theorem capacity {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ m : ℕ, 1 ≤ m → m ≤ level N →
    ∀ A : Finset ℕ, (∀ a ∈ A, a < N) →
    ((bucket C N m A).card:ℝ) ≤ price C * scale N * P N * (m.totient:ℝ)⁻¹ := by
  filter_upwards [ClassCapacity.capacity hc,gap_cost,levels,range_bound hc,
    ProfileSquares.asymptotics] with N h hg hv hr hn
  intro he m hm hle A hA
  have hsub : bucket C N m A ⊆ ClassBand.group C N (levelZ N) m (gap N) A := by
    intro a ha
    obtain ⟨hb,hpart⟩ := mem_filter.mp ha
    have ha' := hA _ (SemiprimeReduction.mem_core.mp hb).1
    have h₁ := part_dvd N (N-a)
    rw [hpart] at h₁
    obtain ⟨u,hu⟩ := h₁
    refine mem_filter.mpr ⟨hb,?_,u,?_,exact_part hn.1 (Nat.sub_pos_of_lt ha')
      (Nat.sub_le N a) hpart hu⟩
    · intro l hl
      obtain ⟨hl₁,hl₂⟩ := Nat.mem_primesLE.mp hl
      exact avoids hr.1 hb hl₂ ((hl₁.trans (le_self_pow₀ hv.1 (by decide : 2 ≠ 0))).trans hv.2.1)
    · omega
  have hp := pos N
  have h₁ := ClassCapacity.coeff_pos hc
  have h₂ := base_nonneg hn.2.1
  refine ((Nat.cast_le.mpr (card_le_card hsub)).trans
    (h he m hm hle (gap N) (gap_good N) A hA)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg
    (by positivity : 0 ≤ ClassCapacity.coeff C * base N * P N)) (by positivity)).trans_eq ?_
  rw [price,← base_scale]
  ring

end
end ClassProfile

/-!
# Harmonic estimates used when several full profiles are counted together
-/
namespace ClassHarmonic
open Finset Real Filter ClassParameters EulerBounds
open scoped Classical
noncomputable section

def mass (S : Finset ℕ) := ∑ d ∈ S, P d / d

theorem interchange {X : ℕ} {S T : Finset ℕ} (hs : S ⊆ Icc 1 X)
    (ht : ∀ n ∈ S, ∀ d ∈ n.divisors, d ∈ T) (f g : ℕ → ℕ → ℝ)
    (hb : ∀ n ∈ S, ∀ d ∈ n.divisors, f n d ≤ g d (n/d))
    (hg : ∀ d b : ℕ, 0 ≤ g d b) :
    (∑ n ∈ S, ∑ d ∈ n.divisors, f n d) ≤ ∑ d ∈ T, ∑ b ∈ Icc 1 (X/d), g d b := by
  let U := S.sigma (fun n => n.divisors)
  let V := T.sigma (fun d => Icc 1 (X/d))
  let F := fun t : (_ : ℕ) × ℕ => (⟨t.2,t.1/t.2⟩ : (_ : ℕ) × ℕ)
  have h (t : (_ : ℕ) × ℕ) (hm : t ∈ U) : F t ∈ V ∧ (F t).1 * (F t).2 = t.1 := by
    obtain ⟨hx,hd⟩ := mem_sigma.mp hm
    have hv := (Nat.mem_divisors.mp hd).1
    have hl := Nat.le_of_dvd (mem_Icc.mp (hs hx)).1 hv
    exact ⟨mem_sigma.mpr ⟨ht _ hx _ hd,mem_Icc.mpr ⟨Nat.div_pos hl (Nat.pos_of_mem_divisors hd),
      Nat.div_le_div_right (mem_Icc.mp (hs hx)).2⟩⟩,Nat.mul_div_cancel' hv⟩
  have hi : Set.InjOn F (U : Set ((_ : ℕ) × ℕ)) := by
    rintro ⟨x,a⟩ hx ⟨y,b⟩ hy he
    have h₁ : x = y := (h _ hx).2.symm.trans ((congrArg (fun p => p.1*p.2) he).trans (h _ hy).2)
    have h₂ : a = b := congrArg Sigma.fst he
    subst x b
    rfl
  have hsum : (∑ t ∈ U, f t.1 t.2) ≤ ∑ t ∈ V, g t.1 t.2 := by
    refine sum_le_sum_of_injOn F hi (image_subset_iff.mpr (fun _ ht => (h _ ht).1)) ?_
      (fun _ _ _ => hg _ _)
    intro t hm
    obtain ⟨hx,hd⟩ := mem_sigma.mp hm
    exact hb _ hx _ hd
  simpa only [U,V,sum_sigma] using hsum

theorem inv_sq {X : ℕ} (hx : 1 ≤ X) :
    (∑ i ∈ Icc 1 X, ((i:ℝ)^2)⁻¹) ≤ 2 := by
  let f (i : ℕ) := -(i:ℝ)⁻¹
  have h (i : ℕ) (hi : i ∈ Icc 1 X) : ((i:ℝ)^2)⁻¹ ≤ 2 * (f (i+1) - f i) := by
    have hi' : (1:ℝ) ≤ i := by exact_mod_cast (mem_Icc.mp hi).1
    have hpos := zero_lt_one.trans_le hi'
    unfold f
    rw [Nat.cast_add,Nat.cast_one]
    field_simp
    linarith
  refine (sum_le_sum h).trans ?_
  rw [← mul_sum,sum_Icc_sub hx]
  unfold f
  rw [Nat.cast_one,inv_one]
  linarith [show 0 ≤ (((X+1:ℕ):ℝ))⁻¹ by positivity]

theorem general {X : ℕ} (hx : 1 ≤ X) :
    mass (Icc 1 X) ≤ 4 * (1 + Real.log X) := by
  let f (n d : ℕ) := 2 * (d:ℝ)⁻¹ / n
  let g (d b : ℕ) := 2 * ((d:ℝ)^2)⁻¹ * (b:ℝ)⁻¹
  have hd (n : ℕ) (hn : n ∈ Icc 1 X) (d : ℕ) (hm : d ∈ n.divisors) : d ∈ Icc 1 X :=
    mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hm,(Nat.le_of_dvd (mem_Icc.mp hn).1
      (Nat.mem_divisors.mp hm).1).trans (mem_Icc.mp hn).2⟩
  have hb (n : ℕ) (_ : n ∈ Icc 1 X) (d : ℕ) (hm : d ∈ n.divisors) :
      f n d ≤ g d (n/d) := by
    have hh : (n:ℝ) = (d:ℝ)*((n/d:ℕ):ℝ) := by
      rw [← Nat.cast_mul,Nat.mul_div_cancel' (Nat.mem_divisors.mp hm).1]
    unfold f g
    rw [hh,div_eq_mul_inv,mul_inv,← inv_pow]
    ring_nf
    exact le_rfl
  have h₁ (n : ℕ) (hn : n ∈ Icc 1 X) : P n / n ≤ ∑ d ∈ n.divisors, f n d := by
    have hu := MeanFactor.majorant hn
    have he : (Icc 1 X).filter (fun d => d ∣ n) = n.divisors := by
      ext d
      refine ⟨fun h => Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2,
        (Nat.ne_of_gt (mem_Icc.mp hn).1)⟩,fun h => mem_filter.mpr ⟨hd n hn d h,
        (Nat.mem_divisors.mp h).1⟩⟩
    rw [← sum_filter,he] at hu
    unfold f
    rw [← Finset.sum_div,← mul_sum]
    exact div_le_div_of_nonneg_right hu (Nat.cast_nonneg _)
  have h₀ := Real.log_natCast_nonneg X
  have h₂ (d : ℕ) (_ : d ∈ Icc 1 X) :
      ∑ b ∈ Icc 1 (X/d), g d b ≤ 2 * ((d:ℝ)^2)⁻¹ * (1+Real.log X) := by
    unfold g
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply le_trans _ (harmonic_le_one_add_log X)
    rw [harmonic_sum]
    exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.div_le_self _ _))
      (fun _ _ _ => by positivity)
  refine ((sum_le_sum h₁).trans (interchange (Subset.refl _) hd f g hb
    (by intro d b; unfold g; positivity))).trans ((sum_le_sum h₂).trans ?_)
  rw [← sum_mul,← mul_sum]
  exact mul_le_mul_of_nonneg_right (by linarith [inv_sq hx]) (by positivity)

end
end ClassHarmonic

/-!
# Absorbing the target's Euler factor by disjoint dilations of the coprime set
-/
namespace ClassCoprime
open Finset Filter Real PrimeFamilies TruncatedProducts FactorLoss EulerBounds
  ClassParameters ClassHarmonic
open scoped Classical
noncomputable section

def blocks (N : ℕ) := N.primeFactors.powerset.filter (fun t => (value t:ℝ) ≤ (Real.log N)^8)
def weight (N : ℕ) := ∑ t ∈ blocks N, ((value t):ℝ)⁻¹
def eligible (N X : ℕ) := (Icc 1 X).filter (fun d => d.Coprime N)

theorem abundant : ∀ᶠ N : ℕ in atTop, P N ≤ 4 * weight N := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 1,ht.eventually (eventually_ge_atTop 2),
    ht.eventually logsum_le, (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1)]
    with N hn hL hw hell
  let L := Real.log N
  change 2 ≤ L at hL
  change 1 ≤ Real.log L at hell
  change W (PrimeBand.primes L) ≤ 3 * Real.log L at hw
  have hL' : 0 < L := by linarith
  have hb : W N.primeFactors ≤ 4 * Real.log L := by
    have h := split_bound hn hL'
    change W N.primeFactors ≤ W (PrimeBand.primes L) + L / L at h
    rw [div_self hL'.ne'] at h
    linarith
  have hY : 1 < L^8 := one_lt_pow₀ (by linarith) (by decide)
  let r := fun p => recip p / (1 + recip p)
  have ht' : 2 * (∑ p ∈ N.primeFactors, Real.log p * r p) ≤ Real.log (L^8) := by
    have ha : (∑ p ∈ N.primeFactors, Real.log p * r p) ≤ W N.primeFactors := by
      refine sum_le_sum (fun p _ => ?_)
      rw [div_eq_mul_inv]
      have hr : 0 ≤ recip p := by unfold recip; positivity
      exact mul_le_mul_of_nonneg_left (div_le_self hr (le_add_of_nonneg_right hr))
        (Real.log_natCast_nonneg p)
    rw [Real.log_pow]
    norm_num
    linarith
  have hc := cut (good.factors N) recip r (fun p _ => by unfold recip; positivity)
    (fun p _ => (div_mul_cancel₀ (recip p) (show 1 + recip p ≠ 0 by unfold recip; positivity)).symm)
    hY ht'
  have he := EulerBounds.compare (good.factors N) hn (fun _ hp => Nat.le_of_mem_primeFactors hp)
  have heq : part recip N.primeFactors (L^8) = weight N := by
    simp only [part,recip,weight,blocks,L,value,Nat.cast_prod,prod_inv_distrib]
  unfold P
  linarith only [he,hc,heq]

theorem block {N X : ℕ} (hL : Real.log N ≤ X) {t : Finset ℕ} (ht : t ∈ blocks N) :
    good t ∧ value t ∣ N ∧ value t ≤ X^8 := by
  obtain ⟨hs,hb⟩ := mem_filter.mp ht
  have h := mem_powerset.mp hs
  exact ⟨(good.factors N).sub h,(value_dvd h).trans (Nat.prod_primeFactors_dvd N),
    by exact_mod_cast hb.trans (pow_le_pow_left₀ (Real.log_natCast_nonneg _) hL 8)⟩

theorem dilation {N X : ℕ} (hL : Real.log N ≤ X) :
    weight N * mass (eligible N X) ≤ mass (Icc 1 (X^9)) := by
  let S := blocks N ×ˢ eligible N X
  let F (x : Finset ℕ × ℕ) := value x.1 * x.2
  have recov (x : Finset ℕ × ℕ) (hx : x ∈ S) : (F x).gcd N = value x.1 := by
    obtain ⟨ht,hd⟩ := mem_product.mp hx
    exact ((mem_filter.mp hd).2.gcd_mul_right_cancel (value x.1)).trans
      (Nat.gcd_eq_left (block hL ht).2.1)
  have hi : Set.InjOn F (S : Set (Finset ℕ × ℕ)) := by
    intro x hx y hy he
    have h₁ := (block hL (mem_product.mp hx).1).1
    have h₂ := (block hL (mem_product.mp hy).1).1
    have hv := (recov x hx).symm.trans ((congrArg (fun z => Nat.gcd z N) he).trans (recov y hy))
    refine Prod.ext (h₁.pf.symm.trans ((congrArg Nat.primeFactors hv).trans h₂.pf)) ?_
    unfold F at he
    rw [← hv] at he
    exact Nat.mul_left_cancel h₁.pos he
  have hm : S.image F ⊆ Icc 1 (X^9) := by
    apply image_subset_iff.mpr
    intro x hx
    obtain ⟨ht,hd⟩ := mem_product.mp hx
    have hh := block hL ht
    obtain ⟨hl,hu⟩ := mem_Icc.mp (mem_filter.mp hd).1
    exact mem_Icc.mpr ⟨Nat.mul_pos hh.1.pos hl,(Nat.mul_le_mul hh.2.2 hu).trans_eq (pow_succ X 8).symm⟩
  have hsum : (∑ x ∈ S, ((value x.1):ℝ)⁻¹ * (P x.2 / x.2)) ≤ mass (Icc 1 (X^9)) := by
    unfold mass
    refine sum_le_sum_of_injOn F hi hm ?_ (fun n _ _ => div_nonneg (pos n).le (by positivity))
    intro x hx
    have hn := (mem_Icc.mp (hm (mem_image_of_mem F hx))).1
    have hsub := Nat.primeFactors_mono (show x.2 ∣ F x from dvd_mul_left _ _)
      (show F x ≠ 0 by omega)
    have hp : P x.2 ≤ P (F x) := ClassParameters.mono (good.factors _) hsub
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hp (Nat.cast_nonneg _))
    unfold F
    rw [Nat.cast_mul,div_eq_mul_inv,div_eq_mul_inv,mul_inv]
    ring
  simpa only [S,sum_product,← mul_sum,← sum_mul,weight,mass] using hsum

theorem harmonic :
    ∀ᶠ N : ℕ in atTop, ∀ X : ℕ, Real.log N ≤ X →
      P N * mass (eligible N X) ≤ 16 * (1 + 9*Real.log X) := by
  filter_upwards [abundant,ProfileSquares.asymptotics] with N ha hn
  intro X hl
  have hx : 1 ≤ X := by exact_mod_cast hn.2.1.trans hl
  have h₁ := (dilation hl).trans (general (one_le_pow₀ hx))
  rw [Nat.cast_pow,Real.log_pow] at h₁
  have hm : 0 ≤ mass (eligible N X) :=
    sum_nonneg (fun d _ => div_nonneg (pos d).le (Nat.cast_nonneg _))
  norm_num at h₁
  linarith only [h₁,mul_le_mul_of_nonneg_right ha hm]

end
end ClassCoprime

/-!
# The reciprocal totients of one multiplicative interval, uniformly in the target
-/
namespace ClassDyadic
open Finset Real Filter ClassParameters ClassHarmonic ClassCoprime ArithmeticFunction
open scoped Classical ArithmeticFunction
noncomputable section

theorem prime_power {a : ℕ} (ha : 0 < vonMangoldt a) : P a ≤ 2 := by
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp (vonMangoldt_pos_iff.mp ha)
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  rw [P,Nat.primeFactors_pow _ hk.ne',hp.primeFactors,EulerBounds.E,prod_singleton,
    EulerBounds.factor,div_le_iff₀ (by linarith)]
  linarith

theorem log_weight (n : ℕ) :
    P n * Real.log n = ∑ d ∈ n.divisors, P n * vonMangoldt (n/d) := by
  rw [← mul_sum]
  congr 1
  have h := Nat.sum_divisorsAntidiagonal (n:=n) (fun x _ => vonMangoldt x)
  rw [Nat.sum_divisorsAntidiagonal' (n:=n) (fun x _ => vonMangoldt x)] at h
  exact vonMangoldt_sum.symm.trans h.symm

theorem chebyshev (X : ℕ) :
    (∑ b ∈ Icc 1 X, vonMangoldt b) ≤ 7 * X := by
  have h₁ := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg X)
  rw [Chebyshev.psi_eq_sum_Icc,Nat.floor_natCast] at h₁
  have h₂ : Real.log 4 + 4 ≤ 7 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)]
  exact (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_left (by decide : (0:ℕ) ≤ 1))
    (fun _ _ _ => vonMangoldt_nonneg)).trans
    (h₁.trans (mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg _)))

theorem log_sum {N X : ℕ} {S : Finset ℕ} (hs : S ⊆ eligible N X) :
    (∑ n ∈ S, P n * Real.log n) ≤ 14 * X * mass (eligible N X) := by
  let f (n d : ℕ) := P n * vonMangoldt (n/d)
  let g (d b : ℕ) := 2 * P d * vonMangoldt b
  have hsub : S ⊆ Icc 1 X := hs.trans (filter_subset _ _)
  have ht (n : ℕ) (hn : n ∈ S) (d : ℕ) (hd : d ∈ n.divisors) : d ∈ eligible N X := by
    obtain ⟨hx,hc⟩ := mem_filter.mp (hs hn)
    have hv := (Nat.mem_divisors.mp hd).1
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
      (Nat.le_of_dvd (mem_Icc.mp hx).1 hv).trans (mem_Icc.mp hx).2⟩,hc.of_dvd_left hv⟩
  have h (n : ℕ) (hn : n ∈ S) (d : ℕ) (hd : d ∈ n.divisors) :
      f n d ≤ g d (n/d) := by
    unfold f g
    rcases (vonMangoldt_nonneg (n:=n/d)).eq_or_lt with hzero|hpos
    · rw [← hzero,mul_zero,mul_zero]
    have h₀ := (mem_Icc.mp (hsub hn)).1
    have h₁ := Nat.pos_of_mem_divisors hd
    have hv := (Nat.mem_divisors.mp hd).1
    have h₂ := Nat.div_pos (Nat.le_of_dvd h₀ hv) h₁
    have hpf : n.primeFactors = (n/d).primeFactors ∪ d.primeFactors := by
      rw [← Nat.primeFactors_mul h₂.ne' h₁.ne',Nat.div_mul_cancel hv]
    apply mul_le_mul_of_nonneg_right _ hpos.le
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (prime_power hpos) (pos d).le)
    rw [P,hpf]
    exact ClassParameters.union (PrimeFamilies.good.factors _) (PrimeFamilies.good.factors _)
  have hg (d b : ℕ) : 0 ≤ g d b :=
    mul_nonneg (mul_nonneg (by norm_num) (pos d).le) vonMangoldt_nonneg
  simp_rw [log_weight]
  refine (interchange hsub ht f g h hg).trans ?_
  unfold mass
  rw [mul_sum]
  refine sum_le_sum (fun d _ => ?_)
  unfold g
  rw [← mul_sum]
  have hu := (chebyshev (X/d)).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_div_le (α:=ℝ) (m:=X) (n:=d)) (by norm_num))
  refine (mul_le_mul_of_nonneg_left hu (mul_nonneg (by norm_num) (pos d).le)).trans_eq ?_
  ring

theorem uniform :
    ∀ᶠ N : ℕ in atTop, ∀ H : ℕ, Real.log N ≤ H →
      ∀ S : Finset ℕ, S ⊆ Icc H (2*H) → (∀ d ∈ S, d.Coprime N) →
      P N * (∑ d ∈ S, (d.totient:ℝ)⁻¹) ≤ 8512 := by
  filter_upwards [ClassCoprime.harmonic,ProfileSquares.asymptotics] with N hm hn
  intro H hH S hs hc
  have h₀ : 1 ≤ H := by exact_mod_cast hn.2.1.trans hH
  have hl : 1 ≤ Real.log H := hn.2.2.1.trans (Real.log_le_log (zero_lt_one.trans_le hn.2.1) hH)
  have hsub : S ⊆ eligible N (2*H) := by
    intro d hd
    obtain ⟨ha,hb⟩ := mem_Icc.mp (hs hd)
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h₀.trans ha,hb⟩,hc _ hd⟩
  have hw (d : ℕ) (hd : d ∈ S) :
      (H:ℝ)*Real.log H * (d.totient:ℝ)⁻¹ ≤ P d * Real.log d := by
    have hy := (mem_Icc.mp (hs hd)).1
    have hx := h₀.trans hy
    have hh : (H:ℝ) ≤ d := Nat.cast_le.mpr hy
    have hp := pos d
    have h₁ := Real.log_le_log (show (0:ℝ) < H by positivity) hh
    rw [← ClassParameters.totient hx]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul hh h₁ (zero_le_one.trans hl)
      (Nat.cast_nonneg _)) (by positivity : 0 ≤ P d / d)).trans_eq ?_
    field_simp
  have h₁ := (sum_le_sum hw).trans (log_sum hsub)
  rw [← mul_sum,Nat.cast_mul,Nat.cast_ofNat] at h₁
  have hh : Real.log N ≤ ((2*H:ℕ):ℝ) := hH.trans (Nat.cast_le.mpr (by omega))
  have h₂ := hm _ hh
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity)] at h₂
  have h₃ : P N * mass (eligible N (2*H)) ≤ 304 * Real.log H := by
    linarith only [h₂,hl,Real.log_two_lt_d9]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < H*Real.log H by positivity)
  linarith only [mul_le_mul_of_nonneg_left h₁ (pos N).le,
    mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℝ) H)]

end
end ClassDyadic

/-!
# Any prescribed factor-of-two interval above log N has the target capacity
-/
namespace ClassInterval
open Finset Filter Real ClassParameters ClassProfile ProfileTransfer ProfileDivisors
  PairedAsymptotic CharacterTransfer SwapAveraging
open scoped Classical
noncomputable section

def localSet (N H : ℕ) (S : Finset ℕ) :=
  S.filter fun n => part N (N-n) ∈ Icc H (2*H)
def shortSet (N H : ℕ) (S : Finset ℕ) :=
  (localSet N H S).filter fun n => part N (N-n) ≤ level N
def cost (C : ℝ) := 8512 * ClassProfile.price C + 400

theorem unit_le {N : ℕ} (hl : 1 ≤ Real.log N) (hll : 1 ≤ Real.log (Real.log N)) :
    unitError N ≤ scale N := by
  unfold unitError scale
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ hl (by decide : 3 ≤ 5))).trans
    (div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ hll)) (by positivity))

theorem large_part (N H : ℕ) (S : Finset ℕ) :
    ((localSet N H S).card:ℝ) ≤ (shortSet N H S).card + (ProfileTypical.long N S).card := by
  have hsub : localSet N H S ⊆ shortSet N H S ∪ ProfileTypical.long N S := by
    intro n hn
    rcases le_or_gt (part N (N-n)) (level N) with hl|hl
    · exact mem_union_left _ (mem_filter.mpr ⟨hn,hl⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hn).1,hl⟩)
  exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)

theorem short_bound {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ H : ℕ, Real.log N ≤ H →
    ∀ A : Finset ℕ, (∀ a ∈ A, a < N) →
      ((shortSet N H (balanced C N A)).card:ℝ) ≤
      8512 * ClassProfile.price C * scale N := by
  filter_upwards [ClassDyadic.uniform,ClassProfile.capacity hc,range_bound hc,
    ProfileSquares.asymptotics] with N hu h hr hn
  intro he H hH A ha
  let S := shortSet N H (balanced C N A)
  let J := S.image (fun a => part N (N-a))
  have hmem (a : ℕ) (hm : a ∈ S) :
      a ∈ bucket C N (part N (N-a)) A ∧ part N (N-a) ∈ Icc H (2*H) ∧
      part N (N-a) ≤ level N ∧ a < N := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hm
    obtain ⟨h₃,h₄⟩ := mem_filter.mp h₁
    exact ⟨mem_filter.mpr ⟨h₃,rfl⟩,h₄,h₂,ha _ (SemiprimeReduction.mem_core.mp h₃).1⟩
  have hj (m : ℕ) (hm : m ∈ J) : 1 ≤ m ∧ m ≤ level N ∧ m ∈ Icc H (2*H) ∧ m.Coprime N := by
    obtain ⟨a,ha',rfl⟩ := mem_image.mp hm
    obtain ⟨hb,hi,hl,hlt⟩ := hmem _ ha'
    exact ⟨part_pos N (Nat.sub_pos_of_lt hlt),hl,hi,ClassProfile.coprime hr.1 hb hlt hl⟩
  have hs : S ⊆ J.biUnion (fun m => bucket C N m A) := by
    intro a ha'
    exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ ha',(hmem _ ha').1⟩
  have hw := hu H hH J (fun _ hm => (hj _ hm).2.2.1) (fun _ hm => (hj _ hm).2.2.2)
  have hc' : (S.card:ℝ) ≤ ∑ m ∈ J, ((bucket C N m A).card:ℝ) := by
    exact_mod_cast (card_le_card hs).trans card_biUnion_le
  refine hc'.trans ((sum_le_sum (fun m hm => h he m (hj _ hm).1 (hj _ hm).2.1 A ha)).trans ?_)
  rw [← mul_sum,mul_assoc]
  have hp := price_pos hc
  have hpos := MarkedUniform.scale_nonneg N
  exact (mul_le_mul_of_nonneg_left hw (by positivity :
    0 ≤ ClassProfile.price C * scale N)).trans_eq (by ring)

theorem right_bound {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ H : ℕ, Real.log N ≤ H →
    ∀ A : Finset ℕ, (∀ a ∈ A, a < N) →
      ((localSet N H (balanced C N A)).card:ℝ) ≤
      8512 * ClassProfile.price C * scale N + 132 * unitError N := by
  filter_upwards [short_bound hc,ProfileTypical.long_bound] with N h ht
  intro he H hH A ha
  exact (large_part N H _).trans (add_le_add (h he H hH A ha)
    (ht _ (fun _ hm => ha _ (SemiprimeReduction.mem_core.mp hm).1)))

theorem event (N H : ℕ) (S : Finset ℕ) :
    cell N 1 ({0} ×ˢ Icc H (2*H)) S = localSet N H S := by
  ext
  simp [localSet,cell,label,Nat.mod_one]

theorem deleted {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ H : ℕ, Real.log N ≤ H →
    ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ((localSet N H D).card:ℝ) ≤ cost C * scale N := by
  filter_upwards [events hc,right_bound hc,ProfileSquares.asymptotics] with N h hu hn
  intro he H hH D A hs ht
  have hd := h 1 le_rfl (positives hn.2.2.1).1 D A hs ht ({0} ×ˢ Icc H (2*H))
  rw [event,event] at hd
  unfold cost
  linarith only [hd,hu he H hH A (fun _ ha => (hs.2.1 _ ha).2.1),unit_le hn.2.1 hn.2.2.1]

theorem added {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ H : ℕ, Real.log N ≤ H →
    ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ((localSet N H A).card:ℝ) ≤ cost C * scale N := by
  filter_upwards [payment hc,right_bound hc,ProfileSquares.asymptotics] with N h hu hn
  intro he H hH D A hs ht
  have hsub : localSet N H A ⊆ localSet N H (balanced C N A) ∪ (A \ balanced C N A) := by
    intro a ha
    obtain ⟨ha',hx⟩ := mem_filter.mp ha
    by_cases hh : a ∈ balanced C N A
    · exact mem_union_left _ (mem_filter.mpr ⟨hh,hx⟩)
    · exact mem_union_right _ (Finset.mem_sdiff.mpr ⟨ha',hh⟩)
  have hd : ((localSet N H A).card:ℝ) ≤ (localSet N H (balanced C N A)).card +
      ((A \ balanced C N A).card:ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  have he' : 0 ≤ unitError N := by unfold unitError; have := hn.2.1; positivity
  unfold cost
  linarith only [hd,hu he H hH A (fun _ ha => (hs.2.1 _ ha).2.1),h.2 D A hs ht,
    unit_le hn.2.1 hn.2.2.1,he']

end
end ClassInterval

/-!
# Pointwise divisor control, summed over all candidate divisors before truncating
-/
namespace SliceControl
open Finset Filter Real SliceKernel ClassLift DivisorMoments PrimeFamilies
  MaskedTarget SieveDiagonal SquareSieve
open scoped Classical
noncomputable section

theorem preserve {N z M m n d : ℕ} {S : Finset ℕ}
    (hM : Auxiliary N z (m.primeFactors ∪ S) M) (hz : 1 ≤ z) (hn : n ∈ Ioo 0 N)
    (hm : m ∣ N-n) (hle : d ≤ z) (hs : Squarefree d)
    (hx : let b := SliceKernel.lift N (z^2) m n
          b*b ≡ b*M [MOD d]) : d ∣ n*(N-n) := by
  obtain ⟨hp,hl⟩ := mem_Ioo.mp hn
  have hv := (Nat.mul_pos hp (Nat.sub_pos_of_lt hl)).ne'
  apply (dvd_value hs hv).mpr
  intro l h
  obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp h
  have h₁ : l ∈ z.primesLE := Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors h).trans hle,hpr⟩
  refine Nat.mem_primeFactors.mpr ⟨hpr,?_,hv⟩
  by_cases h₂ : l ∣ m
  · exact dvd_mul_of_dvd_right (h₂.trans hm) _
  have hu : SliceKernel.lift N (z^2) m n ≡ n [MOD l] :=
    at_unmasked (PrimeWindow.nested (le_self_pow₀ hz (by decide : 2 ≠ 0)) h₁) h₂
  have he : n*n ≡ n*M [MOD l] := (hu.mul hu).symm.trans
    ((hx.of_dvd hd).trans (hu.mul_right _))
  rw [Nat.modEq_iff_dvd' (Nat.mul_le_mul_left n (hl.le.trans hM.ge)),← Nat.mul_sub] at he
  rcases MaskedTarget.support hM hl.le h₁ he with ha|⟨_,ha⟩
  · exact dvd_mul_of_dvd_left ha _
  · exact dvd_mul_of_dvd_right ha _

theorem pointwise {N z M m n : ℕ} {S : Finset ℕ}
    (hM : Auxiliary N z (m.primeFactors ∪ S) M) (hz : 1 ≤ z) (hn : n ∈ Ioo 0 N) :
    weighted N m ((coeffs hM.even hz).kernel M) n ≤
      if m ∣ N-n then tau (n*(N-n))^2 else 0 := by
  rw [weighted]
  split
  next hm =>
    let c := coeffs hM.even hz
    let b := SliceKernel.lift N (z^2) m n
    have hv := (Nat.mul_pos (mem_Ioo.mp hn).1 (Nat.sub_pos_of_lt (mem_Ioo.mp hn).2)).ne'
    have h (d : ℕ) (hd : d ∈ Icc 1 z) :
        |c.atom M d b| ≤ if d ∣ n*(N-n) then (1:ℝ) else 0 := by
      split
      · exact c.atom_bound M b hd
      next h' =>
        by_cases hs : Squarefree d
        · have hh : ¬b*b ≡ b*M [MOD d] :=
            fun hx => h' (preserve hM hz hn hm (mem_Icc.mp hd).2 hs hx)
          simp [Coeff.atom,hh]
        · simp [Coeff.atom,c,coeffs,coef,hs]
    have ha : |c.linear M b| ≤ tau (n*(N-n)) := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans ?_)
      rw [sum_boole]
      exact Nat.cast_le.mpr (card_le_card (fun _ hd =>
        Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,hv⟩))
    rw [Coeff.value]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha 2
  · exact le_rfl

theorem summed {N n : ℕ} (hn : n ∈ Ioo 0 N) (J : Finset ℕ) :
    (∑ m ∈ J, if m ∣ N-n then tau (n*(N-n))^2 else 0) ≤ tau (n*(N-n))^3 := by
  have hv := (Nat.mul_pos (mem_Ioo.mp hn).1 (Nat.sub_pos_of_lt (mem_Ioo.mp hn).2)).ne'
  have hc : ((J.filter (fun m => m ∣ N-n)).card:ℝ) ≤ tau (n*(N-n)) :=
    Nat.cast_le.mpr (card_le_card (fun _ h =>
      Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_right (mem_filter.mp h).2 _,hv⟩))
  rw [← sum_filter,sum_const,nsmul_eq_mul,pow_succ' _ 2]
  exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)

end
end SliceControl

/-!
# Paying once for the transfer and for the exceptional added integers
-/
namespace SliceTail
open Finset Filter Real ProfileDivisors SemiprimeReduction PairedAsymptotic
  ProfileTransfer ClassParameters DivisorMoments CharacterTransfer SwapAveraging
open scoped Classical
noncomputable section

def err (N : ℕ) := (N:ℝ)/(Real.log N)^4

theorem overhead {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, (level N:ℝ)^6 * (tolerance C N + 1) ≤ 2 * err N := by
  filter_upwards [ProfileSquares.asymptotics,scale_bound (2*C+4)] with N h hs
  have hl := h.2.1
  have hp := zero_lt_one.trans_le hl
  have hv := level_power h.1
  have hw := wide_cut (show 0 ≤ 2*C+4 by positivity) hl hv hs
  have he : smoothScale (2*C+4) N = (smoothScale C N)^2 := by
    unfold smoothScale
    rw [show 2*C+4 = C+C+4 by ring,Real.rpow_add hp,Real.rpow_add hp]
    norm_num
    ring
  have ha : (level N:ℝ)^6 ≤ lower C N := by
    rw [lower,le_div_iff₀ (by unfold smoothScale; positivity)]
    rw [lower,he,le_div_iff₀ (by unfold smoothScale; positivity)] at hw
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [sq (Real.sqrt N)]
    refine (le_of_eq ?_).trans (mul_le_mul hv hw (by positivity) (Real.sqrt_nonneg _))
    ring
  have htol : 0 ≤ tolerance C N + 1 := by unfold tolerance; positivity
  have hn : (1:ℝ) ≤ N := by exact_mod_cast h.1
  exact ((mul_le_mul_of_nonneg_right ha htol).trans (price hc hl hn).2).trans_eq
    (mul_div_assoc _ _ _)

theorem large_moment :
    ∀ᶠ N : ℕ in atTop, ∑ a ∈ Ioo 0 N, tau (a*(N-a))^4 ≤ N*(Real.log N)^256 := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually (eventually_ge_atTop ((2:ℝ)^255)),ProfileSquares.asymptotics]
    with N hL h
  change (2:ℝ)^255 ≤ Real.log N at hL
  have hl := h.2.1
  refine (reflected_moment N h.1).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  refine (pow_le_pow_left₀ (by positivity : 0 ≤ 1 + Real.log N)
    (show 1+Real.log N ≤ 2*Real.log N by linarith) 255).trans ?_
  rw [mul_pow,pow_succ' (Real.log N) 255]
  exact mul_le_mul_of_nonneg_right hL (by positivity)

set_option maxRecDepth 8192 in
theorem tail {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      (∑ a ∈ A \ balanced (C+780) N A, tau (a*(N-a))^3) ≤ 3 * err N := by
  filter_upwards [ProfileSquares.asymptotics,large_moment,scale_bound (C+780+1)] with N h hu hb
  intro D A hs ht
  have hl := h.2.1
  have hp := zero_lt_one.trans_le hl
  have hn : (1:ℝ) ≤ N := by exact_mod_cast h.1
  let S := A \ balanced (C+780) N A
  have hsub : S ⊆ Ioo 0 N := by
    intro a ha
    obtain ⟨h₁,h₂,_⟩ := hs.2.1 a (Finset.mem_sdiff.mp ha).1
    exact mem_Ioo.mpr ⟨by omega,h₂⟩
  have hout : (S.card:ℝ) ≤ lower (C+780+1) N * (tolerance C N+1) :=
    WeightedCore.outside hs ht (price (by positivity : 0 ≤ C+780+1) hl hn).1 hl hb
  have he : lower (C+780+1) N = lower C N / (Real.log N)^781 := by
    unfold lower smoothScale
    rw [show C+780+1=C+781 by ring,Real.rpow_add hp]
    norm_num
    ring
  have hsmall : (S.card:ℝ) * (Real.log N)^780 ≤ 2 * err N := by
    rw [he] at hout
    refine (mul_le_mul_of_nonneg_right hout (by positivity : 0 ≤ (Real.log N)^780)).trans ?_
    have ht' := (price hc hl hn).2
    have hnonneg : 0 ≤ lower C N * (tolerance C N + 1) := by
      unfold lower smoothScale tolerance
      positivity
    refine le_trans (le_of_eq ?_) ((div_le_self hnonneg hl).trans
      (ht'.trans_eq (mul_div_assoc _ _ _)))
    field_simp
  have hlarge : (∑ a ∈ S, tau (a*(N-a))^4 / (Real.log N)^260) ≤ err N := by
    rw [← Finset.sum_div]
    refine (div_le_div_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => by positivity)).trans hu) (by positivity : 0 ≤ (Real.log N)^260)).trans_eq ?_
    unfold err
    field_simp
  have hrow (a : ℕ) (_ : a ∈ S) : tau (a*(N-a))^3 ≤ (Real.log N)^780 +
      tau (a*(N-a))^4 / (Real.log N)^260 := by
    have hv := tau_pos (a*(N-a))
    rcases le_or_gt (tau (a*(N-a))) ((Real.log N)^260) with h₁|h₁
    · exact le_add_of_le_of_nonneg ((pow_le_pow_left₀ hv h₁ 3).trans_eq (pow_mul _ 260 3).symm)
        (by positivity)
    · apply le_add_of_nonneg_of_le (by positivity)
      rw [le_div_iff₀ (by positivity),pow_succ _ 3]
      exact mul_le_mul_of_nonneg_left h₁.le (by positivity)
  refine (sum_le_sum hrow).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  linarith only [hsmall,hlarge]

theorem err_le {N : ℕ} (hl : 1 ≤ Real.log N) (hll : 1 ≤ Real.log (Real.log N)) :
    err N ≤ scale N := by
  unfold err scale
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ hl (by decide : 3 ≤ 4))).trans
    (div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ hll)) (by positivity))

end
end SliceTail

/-!
# A summed estimate for arbitrary disjoint or overlapping conditions on the quotient
-/
namespace SliceSum
open Finset Filter Real PrimeFamilies ProfileDivisors ProfileTransfer MarkedUniform
  MaskedTarget SieveDiagonal SemiprimeReduction ClassRow SliceKernel SliceTail
  ClassParameters MaskCapacity CharacterTransfer SwapAveraging DivisorMoments EulerBounds
open scoped Classical
noncomputable section

def piece (N m : ℕ) (S D : Finset ℕ) := D.filter (valid N (levelZ N) m S)
def errorTerm (N m a : ℕ) : ℝ :=
  if m ∣ N-a then tau (a*(N-a))^2 else 0
def budget (C : ℝ) (N : ℕ) (S : Finset ℕ) :=
  ClassCapacity.coeff (C+780) * base N * E S
def charge (N : ℕ) (J : Finset ℕ) := P N * ∑ m ∈ J, (m.totient:ℝ)⁻¹

theorem piece_bound {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ m ∈ Icc 1 (level N), ∀ S : Finset ℕ, good S →
    ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ((piece N m S D).card:ℝ) ≤ budget C N S * P N * (m.totient:ℝ)⁻¹ +
        (∑ a ∈ A \ balanced (C+780) N A, errorTerm N m a) +
        (level N:ℝ)^5 * (tolerance C N + 1) := by
  have hU : 0 ≤ C+780 := by positivity
  filter_upwards [ClassCapacity.weighted_capacity hU,levels,ProfileSquares.asymptotics]
    with N h hv hn
  intro he m hm S hS D A hs ht
  obtain ⟨hm₁,hm₂⟩ := mem_Icc.mp hm
  obtain ⟨M,hM⟩ := build hn.1 he (levelZ N) ((good.factors m).union hS)
  have hz := hv.1
  let k := (coeffs hM.even hz).kernel M
  let F := weighted N m k
  have hm' : (m:ℝ) ≤ level N := Nat.cast_le.mpr hm₂
  have hq : ((levelZ N^2:ℕ):ℝ) ≤ level N := Nat.cast_le.mpr hv.2.1
  have hx : (1:ℝ) ≤ level N := by exact_mod_cast hm₁.trans hm₂
  have hlevel : (m:ℝ)*((levelZ N^2:ℕ):ℝ) ≤ Real.sqrt N := by
    refine (mul_le_mul hm' hq (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans ?_
    rw [← sq]
    exact (pow_le_pow_right₀ hx (by decide : 2 ≤ 8)).trans (level_power hn.1)
  have h₁ : ((piece N m S D).card:ℝ) ≤ ∑ d ∈ D, F d := by
    have hv' (d : ℕ) (hd : d ∈ piece N m S D) : (1:ℝ) ≤ F d :=
      (majorant hM hz hm₁ _ (mem_filter.mp hd).2).symm.le
    have hsub : piece N m S D ⊆ D := filter_subset _ _
    simpa using (sum_le_sum hv').trans
      (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => SliceKernel.nonneg _ _ _ _))
  have hw := h hz m hm₁ hm₂ S hS M hM A (fun _ ha => (hs.2.1 _ ha).2.1)
  have h₂ : (∑ a ∈ A \ balanced (C+780) N A, F a) ≤
      ∑ a ∈ A \ balanced (C+780) N A, errorTerm N m a := by
    refine sum_le_sum (fun a ha => ?_)
    obtain ⟨hl,hr,_⟩ := hs.2.1 a (Finset.mem_sdiff.mp ha).1
    exact SliceControl.pointwise hM hz (mem_Ioo.mpr ⟨by omega,hr⟩)
  have h₃ : (m:ℝ)*((levelZ N^2:ℕ):ℝ)^4 ≤ (level N:ℝ)^5 := by
    rw [pow_succ' _ 4]
    exact mul_le_mul hm' (pow_le_pow_left₀ (by positivity) hq _) (by positivity) (by positivity)
  have htol : 0 ≤ tolerance C N + 1 := by
    unfold tolerance
    have := hn.2.1
    positivity
  refine (h₁.trans (SliceKernel.transfer k hs ht hm₁ hlevel)).trans
    (add_le_add ?_ (mul_le_mul_of_nonneg_right h₃ htol))
  have hsub : balanced (C+780) N A ⊆ A := fun _ ha => (mem_core.mp ha).1
  rw [← sum_sdiff hsub,add_comm (∑ _ ∈ A \ _, _)]
  refine add_le_add (hw.trans_eq ?_) h₂
  unfold budget
  ring

theorem summed {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ J ⊆ Icc 1 (level N), ∀ S : Finset ℕ, good S →
    ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    (∑ m ∈ J, ((piece N m S D).card:ℝ)) ≤ budget C N S * charge N J + 5 * err N := by
  filter_upwards [piece_bound hc,SliceTail.overhead hc,SliceTail.tail hc] with N h ho hu
  intro he J hj S hS D A hs ht
  have h₁ : (∑ m ∈ J, ∑ a ∈ A \ balanced (C+780) N A, errorTerm N m a) ≤
      3 * err N := by
    rw [sum_comm]
    refine le_trans (sum_le_sum ?_) (hu D A hs ht)
    intro a ha
    obtain ⟨hl,hr,_⟩ := hs.2.1 a (Finset.mem_sdiff.mp ha).1
    exact SliceControl.summed (mem_Ioo.mpr ⟨by omega,hr⟩) J
  have hj' : (J.card:ℝ) ≤ level N := by exact_mod_cast (show J.card ≤ level N by
    simpa using card_le_card hj)
  have h₂ : (J.card:ℝ) * ((level N:ℝ)^5 * (tolerance C N + 1)) ≤ 2 * err N := by
    have htol : 0 ≤ tolerance C N + 1 := by
      unfold tolerance
      have := Real.log_natCast_nonneg N
      positivity
    rw [pow_succ' _ 5,mul_assoc] at ho
    exact (mul_le_mul_of_nonneg_right hj' (by positivity)).trans ho
  refine (sum_le_sum (fun m hm => h he m (hj hm) S hS D A hs ht)).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,charge]
  linarith only [h₁,h₂]

end
end SliceSum

/-!
# A common bound for both sides of the swap, with arbitrary sets of possible divisors
-/
namespace SliceSupport
open Finset Filter Real PrimeFamilies ClassParameters ClassRow SliceSum SliceTail
  ProfileDivisors ProfileTransfer MarkedUniform MaskCapacity SwapAveraging
  CharacterTransfer PairedAsymptotic EulerBounds
open scoped Classical
noncomputable section

def chosen (N : ℕ) (J S B : Finset ℕ) :=
  B.filter fun a => ∃ m ∈ J, ∃ u : ℕ, a+m*u=N ∧
    ∀ l ∈ (levelZ N).primesLE, l ∣ u → l ∈ S ∧ ¬l ∣ m

def units (N : ℕ) (J : Finset ℕ) := J.filter fun m => m.Coprime N

def totalCost (C : ℝ) := ClassCapacity.coeff C + ClassCapacity.coeff (C+780)

theorem nonneg {C : ℝ} (hc : 0 ≤ C) : 0 < totalCost C := by
  exact add_pos (ClassCapacity.coeff_pos hc) (ClassCapacity.coeff_pos (by positivity))

theorem small_loss :
    ∀ᶠ N : ℕ in atTop, (level N:ℝ) ≤ scale N := by
  filter_upwards [ClassParameters.levels,ProfileSquares.asymptotics] with N hv hn
  have hl := hn.2.1
  have hll := hn.2.2.1
  have hx : (1:ℝ) ≤ level N := by exact_mod_cast (positives hll).1
  have hh : (1:ℝ) ≤ N := by exact_mod_cast hn.1
  have hl' : (Real.log N)^3 ≤ (level N:ℝ) :=
    (pow_le_pow_right₀ hl (by decide : 3 ≤ 5)).trans hv.2.2.1
  rw [scale,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left hl' (Nat.cast_nonneg _)).trans ?_
  rw [← sq]
  exact (pow_le_pow_right₀ hx (by decide : 2 ≤ 8)).trans
    ((level_power hn.1).trans ((Real.sqrt_le_iff.mpr ⟨by positivity,le_self_pow₀ hh (by decide)⟩).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hll))))

theorem covering {C : ℝ} {N : ℕ} {J D A S : Finset ℕ} (hs : Shape N D A)
    (hj : J ⊆ Icc 1 (level N)) (hz : levelZ N ≤ level N)
    (h : (level N:ℝ) ≤ SemiprimeReduction.lower (C+1) N) :
    chosen N J S (D ∪ A) ⊆ (Icc 1 (level N) ∪ (A \ balanced C N A)) ∪
      ((units N J).biUnion (fun m => piece N m S D) ∪
       (units N J).biUnion (fun m => ClassBand.group C N (levelZ N) m S A)) := by
  intro a ha
  obtain ⟨ham,m,hm,u,he,hu⟩ := mem_filter.mp ha
  obtain ⟨hm₁,hm₂⟩ := mem_Icc.mp (hj hm)
  by_cases hexc : a ∈ Icc 1 (level N) ∪ (A \ balanced C N A)
  · exact mem_union_left _ hexc
  have hside : a ∈ D ∨ a ∈ balanced C N A := by
    rcases mem_union.mp ham with hd|ha
    · exact Or.inl hd
    · exact Or.inr (by
        by_contra hh
        exact hexc (mem_union_right _ (Finset.mem_sdiff.mpr ⟨ha,hh⟩)))
  have hrough (l : ℕ) (hp : l.Prime) (hl : l ≤ level N) : ¬l ∣ a := by
    rcases hside with hd|ha
    · have ha' := (hs.1 a hd).1
      intro hla
      obtain rfl := (ha'.eq_one_or_self_of_dvd l hla).resolve_left hp.ne_one
      exact hexc (mem_union_left _ (mem_Icc.mpr ⟨hp.pos,hl⟩))
    · exact ClassProfile.avoids h ha hp hl
  have hunit : m.Coprime N := by
    by_contra hc
    obtain ⟨l,hp,h₁,h₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have h₃ : l ∣ a+m*u := he.symm ▸ h₂
    exact hrough _ hp ((Nat.le_of_dvd hm₁ h₁).trans hm₂)
      ((Nat.dvd_add_left (dvd_mul_of_dvd_left h₁ u)).mp h₃)
  have hm' : m ∈ units N J := mem_filter.mpr ⟨hm,hunit⟩
  have hv : valid N (levelZ N) m S a := ⟨fun l hl => hrough _ (Nat.mem_primesLE.mp hl).2
    ((Nat.mem_primesLE.mp hl).1.trans hz),u,he,hu⟩
  apply mem_union_right
  rcases hside with hd|ha
  · exact mem_union_left _ (mem_biUnion.mpr ⟨m,hm',mem_filter.mpr ⟨hd,hv⟩⟩)
  · exact mem_union_right _ (mem_biUnion.mpr ⟨m,hm',mem_filter.mpr ⟨ha,hv⟩⟩)

theorem combined {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ J ⊆ Icc 1 (level N), ∀ S : Finset ℕ, good S →
    ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ((chosen N J S (D ∪ A)).card:ℝ) ≤ 8 * scale N +
      totalCost C * base N * E S * charge N (units N J) := by
  filter_upwards [SliceSum.summed hc,ClassCapacity.capacity hc,ClassParameters.levels,
    range_bound hc,ProfileSquares.asymptotics,payment hc,small_loss] with N hd ha hv hr hn hp hl
  intro he J hj S hS D A hs ht
  let I := units N J
  have hi : I ⊆ Icc 1 (level N) := (filter_subset _ _).trans hj
  let V := I.biUnion (fun m => piece N m S D)
  let W := I.biUnion (fun m => ClassBand.group C N (levelZ N) m S A)
  have hu : (V.card:ℝ) ≤ budget C N S * charge N I + 5 * err N := by
    refine le_trans ?_ (hd he I hi S hS D A hs ht)
    exact_mod_cast (card_biUnion_le (s:=I) (t:=fun m => piece N m S D))
  have hw : (W.card:ℝ) ≤ ClassCapacity.coeff C * base N * E S * charge N I := by
    have hu' := sum_le_sum (s:=I) (fun m hm => ha he m (mem_Icc.mp (hi hm)).1
      (mem_Icc.mp (hi hm)).2 S hS A (fun _ h => (hs.2.1 _ h).2.1))
    rw [← mul_sum] at hu'
    refine le_trans ?_ (hu'.trans_eq ?_)
    · exact_mod_cast (card_biUnion_le (s:=I) (t:=fun m => ClassBand.group C N (levelZ N) m S A))
    · unfold charge
      ring
  have hz := (le_self_pow₀ hv.1 (by decide : 2 ≠ 0)).trans hv.2.1
  have hb : ((chosen N J S (D ∪ A)).card:ℝ) ≤
      ((level N:ℝ) + (A \ balanced C N A).card) + (V.card + (W.card:ℝ)) := by
    have h := (card_le_card (covering hs hj hz hr.1 (S:=S))).trans ((card_union_le _ _).trans
      (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)))
    rw [Nat.card_Icc,Nat.add_sub_cancel] at h
    exact_mod_cast h
  change ((chosen N J S (D ∪ A)).card:ℝ) ≤ 8 * scale N + totalCost C * base N * E S * charge N I
  unfold budget at hu
  unfold totalCost
  linarith only [hb,hu,hw,hl,hp.2 D A hs ht,err_le hn.2.1 hn.2.2.1,
    ClassInterval.unit_le hn.2.1 hn.2.2.1]

end
end SliceSupport

/-!
# A logarithmically wide interval at any location, including its low end
-/
namespace SliceIntervals
open Finset Real Filter ClassParameters ClassCoprime ClassHarmonic SliceSum SliceSupport
  ProfileDivisors PrimeFamilies
open scoped Classical
noncomputable section

theorem partition (N : ℕ) (J : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
    charge N J = charge N (J.filter p) + charge N (J.filter fun m => ¬p m) := by
  unfold charge
  rw [← mul_add,sum_filter_add_sum_filter_not]

theorem multiple :
    ∀ᶠ N : ℕ in atTop, ∀ t H : ℕ, Real.log N ≤ H →
      ∀ J ⊆ Icc H (2^t*H), (∀ d ∈ J, d.Coprime N) →
      charge N J ≤ 8512 * ((t:ℝ)+1) := by
  filter_upwards [ClassDyadic.uniform] with N h
  intro t
  induction t with
  | zero =>
    intro H hh J hj hc
    have hsub : J ⊆ Icc H (2*H) := by
      simp only [pow_zero,one_mul] at hj
      exact hj.trans (Icc_subset_Icc_right (by omega))
    simpa [charge] using h H hh J hsub hc
  | succ t ih =>
    intro H hh J hj hc
    let B := 2^t*H
    have hB : H ≤ B := Nat.le_mul_of_pos_left H (by positivity)
    have h₁ : J.filter (fun n => n ≤ B) ⊆ Icc H (2^t*H) := by
      intro n hn
      obtain ⟨hn₁,hn₂⟩ := mem_filter.mp hn
      exact mem_Icc.mpr ⟨(mem_Icc.mp (hj hn₁)).1,hn₂⟩
    have h₂ : J.filter (fun n => ¬ n ≤ B) ⊆ Icc B (2*B) := by
      intro n hn
      obtain ⟨hn₁,hn₂⟩ := mem_filter.mp hn
      have hu := (mem_Icc.mp (hj hn₁)).2
      rw [pow_succ',mul_assoc] at hu
      exact mem_Icc.mpr ⟨le_of_not_ge hn₂,hu⟩
    have hu := ih H hh _ h₁ (fun d hd => hc d (mem_filter.mp hd).1)
    have hv := h B (hh.trans (Nat.cast_le.mpr hB)) _ h₂ (fun d hd => hc d (mem_filter.mp hd).1)
    rw [partition N J (fun n => n ≤ B),Nat.cast_succ]
    refine le_trans (add_le_add hu hv) ?_
    linarith

theorem small_charge :
    ∀ᶠ N : ℕ in atTop, ∀ J ⊆ Icc 1 ⌈Real.log N⌉₊, (∀ d ∈ J, d.Coprime N) →
      charge N J ≤ 304 * Real.log (Real.log N) := by
  filter_upwards [ClassCoprime.harmonic,ProfileSquares.asymptotics] with N h hn
  intro J hj hc
  let L := Real.log N
  let X := ⌈L⌉₊
  have hx : L ≤ X := Nat.le_ceil L
  have h₁ : 1 ≤ L := hn.2.1
  have h₂ : 1 ≤ Real.log L := hn.2.2.1
  have hu : (X:ℝ) ≤ 2*L := (Nat.ceil_lt_add_one (zero_le_one.trans h₁)).le.trans (by linarith)
  have hs : J ⊆ eligible N X := fun _ hd => mem_filter.mpr ⟨hj hd,hc _ hd⟩
  have hm : (∑ d ∈ J, (d.totient:ℝ)⁻¹) ≤ mass (eligible N X) := by
    refine le_trans (le_of_eq (sum_congr rfl ?_))
      (sum_le_sum_of_subset_of_nonneg hs (fun d _ _ => div_nonneg (pos d).le (by positivity)))
    intro d hd
    exact (ClassParameters.totient (mem_Icc.mp (hj hd)).1).symm
  have hlog := Real.log_le_log (zero_lt_one.trans_le (h₁.trans hx)) hu
  rw [Real.log_mul (by norm_num) (by positivity)] at hlog
  refine ((mul_le_mul_of_nonneg_left hm (pos N).le).trans (h X hx)).trans ?_
  change _ ≤ 304 * Real.log L
  linarith only [hlog,h₂,Real.log_two_lt_d9]

def interval (N H : ℕ) (b : ℝ) :=
  (Icc 1 (level N)).filter fun m => H ≤ m ∧ (m:ℝ) ≤ H*(Real.log N)^b
def lengthCost (b : ℝ) : ℝ := 304 + 8512*(2*b+2)

theorem wide_charge :
    ∀ᶠ N : ℕ in atTop, ∀ b : ℝ, 0 ≤ b → ∀ H : ℕ,
      charge N (units N (interval N H b)) ≤ lengthCost b * Real.log (Real.log N) := by
  filter_upwards [small_charge,multiple,ProfileSquares.asymptotics] with N h₁ h₂ hn
  intro b hb H
  let L := Real.log N
  let R := ⌈L⌉₊
  let B := max H R
  let J := units N (interval N H b)
  let t := ⌈2*b*Real.log L⌉₊
  have hl : 1 ≤ L := hn.2.1
  have hll : 1 ≤ Real.log L := hn.2.2.1
  have hpos := zero_lt_one.trans_le hl
  have hx : L ≤ B := (Nat.le_ceil L).trans (Nat.cast_le.mpr (le_max_right _ _))
  have ht : L^b ≤ (2:ℝ)^t := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_rpow hpos,Real.log_pow]
    have hv : 2*b*Real.log L ≤ t := Nat.le_ceil _
    linarith only [hv,mul_le_mul_of_nonneg_left
      (show (1:ℝ)/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg (α:=ℝ) t)]
  have hlow : J.filter (fun d => d ≤ R) ⊆ Icc 1 ⌈Real.log N⌉₊ := by
    intro d hd
    obtain ⟨hmem,hle⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp (mem_filter.mp hmem).1).1).1,hle⟩
  have hhigh : J.filter (fun d => ¬d ≤ R) ⊆ Icc B (2^t*B) := by
    intro d hd
    obtain ⟨hmem,hle⟩ := mem_filter.mp hd
    obtain ⟨hlo,hu⟩ := (mem_filter.mp (mem_filter.mp hmem).1).2
    refine mem_Icc.mpr ⟨max_le hlo (le_of_not_ge hle),?_⟩
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm]
    exact hu.trans (mul_le_mul (Nat.cast_le.mpr (le_max_left _ _)) ht (by positivity) (by positivity))
  have hh := h₁ _ hlow (fun d hd => (mem_filter.mp (mem_filter.mp hd).1).2)
  have hh' := h₂ t B hx _ hhigh (fun d hd => (mem_filter.mp (mem_filter.mp hd).1).2)
  have hcost : (t:ℝ) < 2*b*Real.log L + 1 := Nat.ceil_lt_add_one (by positivity)
  rw [partition N J (fun d => d ≤ R)]
  refine le_trans (add_le_add hh hh') ?_
  change 304 * Real.log L + _ ≤ lengthCost b * Real.log L
  unfold lengthCost
  linarith only [hcost,hll]

end
end SliceIntervals

/-!
# A movable multiplicative interval for a divisor leaving a rough quotient
-/
namespace SliceWindow
open Finset Filter Real PrimeFamilies ProfileDivisors MarkedUniform
  SwapAveraging CharacterTransfer SliceSum SliceSupport SliceIntervals
  MaskCapacity PairedAsymptotic EulerBounds
open scoped Classical
noncomputable section

def cost (C b : ℝ) := 8 + totalCost C * lengthCost b
def rough (z u : ℕ) := ∀ p ∈ z.primesLE, ¬ p ∣ u
def caught (N H : ℕ) (b : ℝ) (B : Finset ℕ) :=
  B.filter fun n => ∃ m ∈ interval N H b, ∃ u : ℕ, n+m*u=N ∧ rough (levelZ N) u

theorem cost_pos {C b : ℝ} (hc : 0 ≤ C) (hb : 0 ≤ b) : 0 < cost C b := by
  have := SliceSupport.nonneg hc
  unfold cost lengthCost
  positivity

theorem same (N H : ℕ) (b : ℝ) (B : Finset ℕ) :
    caught N H b B = chosen N (interval N H b) ∅ B := by
  ext
  unfold caught chosen
  rw [mem_filter,mem_filter]
  simp [rough]

theorem estimate {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ b : ℝ, 0 ≤ b → ∀ H : ℕ,
    ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ((caught N H b (D ∪ A)).card:ℝ) ≤ cost C b * scale N := by
  filter_upwards [combined hc,wide_charge,ProfileSquares.asymptotics] with N h hw hn
  intro he b hb H D A hs ht
  have hp := SliceSupport.nonneg hc
  have hv := base_nonneg hn.2.1
  rw [same]
  refine (h he _ (filter_subset _ _) ∅ (by simp [good]) D A hs ht).trans ?_
  rw [E,prod_empty,mul_one]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hw b hb H)
    (by positivity : 0 ≤ totalCost C * base N))).trans_eq ?_
  rw [cost,← base_scale]
  ring

def partAt (N z x : ℕ) := Nat.gcd (value z.primesLE ^ N) x
def fullPart (N n : ℕ) := partAt N (levelZ N) (N-n)

theorem supported {N z x : ℕ} (hn : 1 ≤ N) :
    (partAt N z x).primeFactors ⊆ z.primesLE := by
  have hg : good z.primesLE := fun _ h => (Nat.mem_primesLE.mp h).2
  have ht := Nat.primeFactors_mono (Nat.gcd_dvd_left (value z.primesLE ^ N) x)
    (pow_pos hg.pos N).ne'
  rwa [Nat.primeFactors_pow _ (show N ≠ 0 by omega),hg.pf] at ht

theorem divides {N z x m : ℕ} (hx : 0 < x) (hx' : x ≤ N) (hd : m ∣ x)
    (hs : m.primeFactors ⊆ z.primesLE) : m ∣ partAt N z x := by
  have hm := Nat.le_of_dvd hx hd
  have hp := (Nat.pos_of_dvd_of_pos hd hx).ne'
  exact Nat.dvd_gcd ((Nat.dvd_prod_primeFactors_pow_self hp).trans
    ((pow_dvd_pow_of_dvd (value_dvd hs) m).trans (pow_dvd_pow _ (hm.trans hx')))) hd

theorem quotient {N z x : ℕ} (hx : 0 < x) (hx' : x ≤ N) :
    ∃ u : ℕ, x = partAt N z x * u ∧ rough z u := by
  let m := partAt N z x
  have hm : 0 < m := Nat.gcd_pos_of_pos_right _ hx
  have hd : m ∣ x := Nat.gcd_dvd_right _ _
  obtain ⟨u,hu⟩ := hd
  refine ⟨u,hu,?_⟩
  intro p hp hpu
  have hpr := (Nat.mem_primesLE.mp hp).2
  have ht : (m*p).primeFactors ⊆ z.primesLE := by
    rw [Nat.primeFactors_mul hm.ne' hpr.ne_zero,hpr.primeFactors]
    exact union_subset (supported (hx.trans_le hx')) (singleton_subset_iff.mpr hp)
  have hv : m*p ∣ m := divides hx hx' (show m*p ∣ x by rw [hu]; exact Nat.mul_dvd_mul_left _ hpu) ht
  exact (lt_mul_of_one_lt_right hm hpr.one_lt).not_ge (Nat.le_of_dvd hm hv)

theorem included {N H n : ℕ} {b : ℝ} {B : Finset ℕ} (hn : n < N) (hm : n ∈ B)
    (hi : fullPart N n ∈ interval N H b) : n ∈ caught N H b B := by
  obtain ⟨u,hu,hr⟩ := quotient (z:=levelZ N) (Nat.sub_pos_of_lt hn) (Nat.sub_le _ _)
  refine mem_filter.mpr ⟨hm,_,hi,u,?_,hr⟩
  unfold fullPart
  rw [← hu]
  omega

theorem full_interval {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ b : ℝ, 0 ≤ b → ∀ H : ℕ,
    ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      (((D ∪ A).filter fun n => fullPart N n ∈ interval N H b).card:ℝ) ≤ cost C b * scale N := by
  filter_upwards [estimate hc] with N h
  intro he b hb H D A hs ht
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (h he b hb H D A hs ht)
  intro n hn
  obtain ⟨hm,hi⟩ := mem_filter.mp hn
  exact included ((mem_union.mp hm).elim (fun hd => (hs.1 _ hd).2)
    (fun ha => (hs.2.1 _ ha).2.1)) hm hi

end
end SliceWindow

/-!
# Preserving a large minimum degree after excluding the chosen intervals on both sides
-/
namespace SliceGraph
open Finset Filter Real ProfileFamily ProfileRows ProfileDivisors ProfileTransfer
  ProfileGraph ProfilePruning ProfileReduction SwapAveraging CharacterTransfer
  PairedAsymptotic
open scoped Classical
noncomputable section

theorem robust {C : ℝ} {N : ℕ} {D A : Finset ℕ} {f : ℕ → ℕ → ℕ} {V : ℕ → Finset ℕ}
    (hl : 8 ≤ Real.log N) (hx : 1 ≤ level N) (hs : Shape N D A)
    (h : system C N D A (moduli N) id f V)
    {R Y : Finset ℕ} (hr : R ⊆ rows N D V) (hbig : 15 * (D.card:ℝ) ≤ 16 * R.card)
    (hy : 32 * (Y.card:ℝ) ≤ D.card) :
    ∃ U ⊆ R, ∃ W ⊆ balanced C N A \ Y,
      (D.card:ℝ) / 4 ≤ U.card ∧ (D.card:ℝ) / 4 ≤ W.card ∧
      (∀ d ∈ U, (level N:ℝ) / 4 ≤ right (edge N f V) W d) ∧
      (∀ a ∈ W, (level N:ℝ) / 4 ≤ left (edge N f V) U a) := by
  let G := edge N f V
  let B := balanced C N A \ Y
  let T := balanced C N A \ B
  have hsub : B ⊆ A := fun _ ha =>
    (SemiprimeReduction.mem_core.mp (Finset.mem_sdiff.mp ha).1).1
  have ht : T ⊆ Y := by
    intro a ha
    obtain ⟨ha',hh⟩ := Finset.mem_sdiff.mp ha
    exact by_contra (fun hn => hh (Finset.mem_sdiff.mpr ⟨ha',hn⟩))
  have hb : (B.card:ℝ) ≤ D.card := Nat.cast_le.mpr ((card_le_card hsub).trans_eq hs.2.2.1.symm)
  have hr' : (R.card:ℝ) ≤ D.card := Nat.cast_le.mpr (card_le_card (hr.trans (filter_subset _ _)))
  have hx' : (0:ℝ) < level N := by positivity
  have hu : (7/8:ℝ)*R.card*level N ≤ edges G R B + (Y.card:ℝ)*level N := by
    have he : edges G R T + edges G R B = edges G R (balanced C N A) := by
      simp only [ProfileGraph.reverse]
      exact sum_sdiff (show B ⊆ balanced C N A from Finset.sdiff_subset)
    refine (dense hl h hr).trans ?_
    rw [← he,add_comm]
    exact add_le_add le_rfl ((bounds h R T).2.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card ht)) hx'.le))
  have hlow : D.card / (4:ℝ) * level N ≤ score G (level N) R B := by
    unfold score
    linarith only [hu,mul_le_mul_of_nonneg_right hb hx'.le,mul_le_mul_of_nonneg_right hr' hx'.le,
      mul_le_mul_of_nonneg_right hbig hx'.le,mul_le_mul_of_nonneg_right hy hx'.le,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) D.card) hx'.le]
  obtain ⟨U,hU,W,hw,hc,hd,ha⟩ := prune G (level N) R B
  have he : D.card / (4:ℝ) * level N ≤ edges G U W := (hlow.trans hc).trans
    (sub_le_self _ (by positivity))
  obtain ⟨h₁,h₂⟩ := bounds h U W
  exact ⟨U,hU,W,hw,le_of_mul_le_mul_right (he.trans h₁) hx',
    le_of_mul_le_mul_right (he.trans h₂) hx',hd,ha⟩

def survives (C : ℝ) (k N : ℕ) (D A Y U W : Finset ℕ)
    (f : ℕ → ℕ → ℕ) (V : ℕ → Finset ℕ) : Prop :=
  obstruction C k N D A U W f V ∧ Disjoint (U ∪ W) Y

theorem arbitrary_exclusion {C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      (D.card:ℝ) ≤ B * scale N ∨
      ∃ f V, ∀ Y : Finset ℕ, (Y.card:ℝ) ≤ K * scale N →
        ∃ U W, survives C k N D A Y U W f V := by
  obtain ⟨R,hR,hr⟩ := WindowSpread.controls hC
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  let Z := WindowSpread.loss C R k + 670
  let B := 32 * (Z + K)
  have hZ : 0 < Z := by
    have := MarkedUniform.constant_pos hC
    have := LocalCapacity.positive hC
    have hk' : 0 < LogWindow.costK k := by unfold LogWindow.costK; positivity
    unfold Z WindowSpread.loss
    positivity
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B,hB,?_⟩
  filter_upwards [hr,all_moduli hC,ProfileRows.capacity,ProfileSquares.asymptotics,
    hg.eventually (eventually_ge_atTop 8)] with N hu he hx hl hL
  intro heven D A hs ht
  by_cases hb : (D.card:ℝ) ≤ B * scale N
  · exact Or.inl hb
  right
  obtain ⟨f,V,h⟩ := he D A hs ht
  refine ⟨f,V,?_⟩
  intro Y hy
  let S := residual C k N D A V
  have hh := discard k hl.2.1 hl.2.2.1 hx.1 h
  have hd : (D.card:ℝ) ≤ S.card + Z * scale N := by
    unfold S Z
    linarith only [hu heven k hk D A hs ht,hh]
  have hsub : ((S.card):ℝ) ≤ (S \ Y).card + (Y.card:ℝ) := by
    exact_mod_cast (card_le_card_sdiff_add_card (s:=S) (t:=Y))
  unfold B at hb
  have hbig : 15 * (D.card:ℝ) ≤ 16 * (S \ Y).card := by
    linarith only [hd,hy,hsub,lt_of_not_ge hb,Nat.cast_nonneg (α:=ℝ) D.card]
  have hsmall : 32 * (Y.card:ℝ) ≤ D.card := by
    linarith only [lt_of_not_ge hb,hy,mul_nonneg hZ.le (MarkedUniform.scale_nonneg N)]
  have hrows : S \ Y ⊆ rows N D V := Finset.sdiff_subset.trans inter_subset_right
  obtain ⟨U,hU,W,hW,hrest⟩ := robust hL hx.1 hs h hrows hbig hsmall
  refine ⟨U,W,⟨h,hU.trans Finset.sdiff_subset,hW.trans Finset.sdiff_subset,hrest⟩,?_⟩
  refine disjoint_left.mpr (fun n hn hn' => ?_)
  rcases mem_union.mp hn with hd'|ha'
  · exact (Finset.mem_sdiff.mp (hU hd')).2 hn'
  · exact (Finset.mem_sdiff.mp (hW ha')).2 hn'

end
end SliceGraph

/-!
# Excluding finitely many movable intervals, after the joint matching has been fixed

The estimate in Claim remains open. The original target is unchanged.
-/
namespace SliceReduction
open Finset Filter Real ProfileFamily ProfileReduction SliceGraph
  SwapAveraging CharacterTransfer PairedAsymptotic
open scoped Classical
noncomputable section

def excluded (N : ℕ) (b : ℝ) (I J B : Finset ℕ) :=
  ((insert 1 I).biUnion fun H => SliceWindow.caught N H b B) ∪
  (J.biUnion fun H => ClassInterval.localSet N H B)

def allowed (N r : ℕ) (I J : Finset ℕ) : Prop :=
  I.card ≤ r ∧ J.card ≤ r ∧ ∀ H ∈ J, Real.log N ≤ H

def cost (C b : ℝ) (r : ℕ) :=
  ((r:ℝ)+1) * SliceWindow.cost C b + r * (2 * ClassInterval.cost C)

theorem cost_pos {C b : ℝ} (hc : 0 ≤ C) (hb : 0 ≤ b) (r : ℕ) : 0 < cost C b r := by
  have := SliceWindow.cost_pos hc hb
  have := ClassProfile.price_pos hc
  unfold cost ClassInterval.cost
  positivity

theorem union_bound (I : Finset ℕ) (f : ℕ → Finset ℕ) {r : ℝ} (hr : (I.card:ℝ) ≤ r)
    {M : ℝ} (hm : 0 ≤ M) (h : ∀ i ∈ I, ((f i).card:ℝ) ≤ M) :
    ((I.biUnion f).card:ℝ) ≤ r*M := by
  have h₁ : ((I.biUnion f).card:ℝ) ≤ ∑ i ∈ I, ((f i).card:ℝ) := by
    exact_mod_cast (card_biUnion_le (s:=I) (t:=f))
  have h₂ := sum_le_sum h
  rw [sum_const,nsmul_eq_mul] at h₂
  exact (h₁.trans h₂).trans (mul_le_mul_of_nonneg_right hr hm)

theorem estimate {C b : ℝ} (hc : 0 ≤ C) (hb : 0 ≤ b) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ (r : ℕ) (I J : Finset ℕ), allowed N r I J →
      ((excluded N b I J (D ∪ A)).card:ℝ) ≤ cost C b r * scale N := by
  filter_upwards [SliceWindow.estimate hc,ClassInterval.deleted hc,ClassInterval.added hc]
    with N h hd ha
  intro he D A hs ht r I J hm
  have hp := MarkedUniform.scale_nonneg N
  have hp₁ := SliceWindow.cost_pos hc hb
  have hp₂ : 0 < ClassInterval.cost C := by
    have := ClassProfile.price_pos hc
    unfold ClassInterval.cost
    positivity
  have hi : ((insert 1 I).card:ℝ) ≤ (r:ℝ)+1 := by
    exact_mod_cast (card_insert_le 1 I).trans (Nat.add_le_add_right hm.1 1)
  have h₁ := union_bound (insert 1 I) (fun H => SliceWindow.caught N H b (D ∪ A)) hi
    (mul_nonneg hp₁.le hp) (fun H _ => h he b hb H D A hs ht)
  have hx (H : ℕ) (hH : H ∈ J) :
      ((ClassInterval.localSet N H (D ∪ A)).card:ℝ) ≤ 2 * ClassInterval.cost C * scale N := by
    have hu : ((ClassInterval.localSet N H (D ∪ A)).card:ℝ) ≤
        (ClassInterval.localSet N H D).card + ((ClassInterval.localSet N H A).card:ℝ) := by
      unfold ClassInterval.localSet
      rw [filter_union]
      exact_mod_cast card_union_le _ _
    have hh := hm.2.2 H hH
    linarith only [hu,hd he H hh D A hs ht,ha he H hh D A hs ht]
  have h₂ := union_bound J (fun H => ClassInterval.localSet N H (D ∪ A))
    (Nat.cast_le.mpr hm.2.1) (by positivity : 0 ≤ 2 * ClassInterval.cost C * scale N) hx
  unfold excluded cost
  refine le_trans ?_ ((add_le_add h₁ h₂).trans_eq (by ring))
  exact_mod_cast card_union_le _ _

theorem dichotomy {C b : ℝ} (hc : 0 ≤ C) (hb : 0 ≤ b) {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      (D.card:ℝ) ≤ B * scale N ∨
      ∃ f V, system C N D A (ProfileRows.moduli N) id f V ∧
        ∀ I J : Finset ℕ, allowed N r I J →
          ∃ U W, survives C k N D A (excluded N b I J (D ∪ A)) U W f V := by
  obtain ⟨B,hB,h⟩ := arbitrary_exclusion hc (cost_pos hc hb r).le hk
  refine ⟨B,hB,?_⟩
  filter_upwards [h,estimate hc hb] with N hu he
  intro hn D A hs ht
  rcases hu hn D A hs ht with hd|⟨f,V,hf⟩
  · exact Or.inl hd
  have h₀ : allowed N r ∅ ∅ := by simp [allowed]
  obtain ⟨_,_,h₁⟩ := hf _ (he hn D A hs ht r ∅ ∅ h₀)
  exact Or.inr ⟨f,V,h₁.1.1,fun I J hm => hf _ (he hn D A hs ht r I J hm)⟩

def Claim (k r : ℕ) (b : ℝ) : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∃ M : ℝ, 0 < M ∧ ∀ᶠ N : ℕ in atTop, Even N →
    ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ f V, system C N D A (ProfileRows.moduli N) id f V →
    ∃ I J : Finset ℕ, allowed N r I J ∧
      ∀ U W, survives C k N D A (excluded N b I J (D ∪ A)) U W f V →
        (U.card:ℝ) ≤ M * scale N

theorem exact_intervals {k : ℕ} (hk : 1 ≤ k) (r : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    SemiprimeReduction.Published ↔ Claim k r b := by
  constructor
  · intro h C hc
    obtain ⟨M,hM,he⟩ := (ProfileReduction.exact_graph hk).mp h C hc
    refine ⟨M,hM,?_⟩
    filter_upwards [he] with N hn
    intro heven D A hs ht f V _
    exact ⟨∅,∅,by simp [allowed],fun U W hg => hn heven D A hs ht U W f V hg.1⟩
  · intro h
    apply ExplicitCertificates.exact_free.mpr
    intro C hc
    obtain ⟨M,hM,he⟩ := h C hc
    obtain ⟨B,hB,hd⟩ := dichotomy hc hb hk r
    refine ⟨B + 4*M,by positivity,?_⟩
    filter_upwards [he,hd] with N hn hr
    intro heven D A hs ht
    have hsub : Restorable.free N D A ⊆ D := Finset.sdiff_subset
    refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
    have hpos := MarkedUniform.scale_nonneg N
    rcases hr heven D A hs ht with hsmall|⟨f,V,hf,hu⟩
    · rw [add_mul]
      exact le_add_of_le_of_nonneg hsmall (by positivity)
    · obtain ⟨I,J,hm,hw⟩ := hn heven D A hs ht f V hf
      obtain ⟨U,W,hg⟩ := hu I J hm
      linarith only [hw U W hg,hg.1.2.2.2.1,mul_nonneg hB.le hpos]

end
end SliceReduction
