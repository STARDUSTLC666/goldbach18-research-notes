import Mathlib

/-!
# Explicit two-sided sieve bounds for the Goldbach U4 problem

The final section proves FiniteEnergy.Certificates with no extra assumptions.
See ExplicitCertificates.active_estimate, ExplicitCertificates.no_free_estimate,
ExplicitCertificates.representation_estimate, ExplicitCertificates.exact_free
and ExplicitCertificates.rare. The bound on all free deletions remains open.
-/

namespace PrimeWindow
open Filter Topology Finset Real

noncomputable def theta (n : ℕ) := ∑ p ∈ n.primesLE, Real.log p
noncomputable def logSum (n : ℕ) := ∑ p ∈ n.primesLE, Real.log p / (p : ℝ)
noncomputable def aux (n : ℕ) := logSum n - theta n / n

theorem theta_bounds :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) / 2 ≤ theta n ∧ theta n ≤ 2*n := by
  have h := Chebyshev.tendsto_theta_div_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 0, h.eventually
    (Ioo_mem_nhds (by norm_num : (1:ℝ)/2 < 1) (by norm_num : (1:ℝ) < 2))] with n hn e
  change Chebyshev.theta (n : ℝ) / n ∈ Set.Ioo ((1:ℝ)/2) 2 at e
  rw [Chebyshev.theta_eq_sum_primesLE_log] at e
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  unfold theta
  constructor
  · linarith [(lt_div_iff₀ hn').mp e.1]
  · exact ((div_lt_iff₀ hn').mp e.2).le

theorem nested {x y : ℕ} (h : x ≤ y) : x.primesLE ⊆ y.primesLE := by
  intro p hp
  obtain ⟨a,b⟩ := Nat.mem_primesLE.mp hp
  exact Nat.mem_primesLE.mpr ⟨a.trans h,b⟩

theorem aux_step (n : ℕ) (hn : 0 < n) (hb : (n : ℝ)/2 ≤ theta n) :
    Real.log ((n:ℝ)+1) / 4 + aux n ≤ Real.log n / 4 + aux (n+1) := by
  have h : logSum (n+1) - logSum n = (theta (n+1) - theta n) / ((n:ℝ)+1) := by
    have sub := nested (Nat.le_succ n)
    unfold logSum theta
    rw [← eq_sub_iff_add_eq.mpr (sum_sdiff sub),← eq_sub_iff_add_eq.mpr (sum_sdiff sub),
      Finset.sum_div]
    apply sum_congr rfl
    intro p hp
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hp
    obtain ⟨h₃,h₄⟩ := Nat.mem_primesLE.mp h₁
    have hnot : ¬ p ≤ n := fun e => h₂ (Nat.mem_primesLE.mpr ⟨e,h₄⟩)
    simp [show p = n+1 by omega]
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have hp' : (0:ℝ) < n+1 := by positivity
  have hlog : Real.log ((n:ℝ)+1) - Real.log n ≤ 1 / n := by
    rw [← Real.log_div hp'.ne' hp.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hp' hp)).trans ?_
    rw [add_div,div_self hp.ne']
    linarith
  have hdiff : 1 / (4*(n:ℝ)) ≤ theta n / n - theta n / ((n:ℝ)+1) := by
    field_simp
    nlinarith
  rw [sub_div] at h
  unfold aux
  push_cast
  rw [show 1 / (4*(n:ℝ)) = 1 / (n:ℝ) / 4 by ring] at hdiff
  linarith

end PrimeWindow

namespace UniformSieve
open Finset

def cell (N d a : ℕ) := (range N).filter (fun n => n % d = a)

theorem mem_cell {N d a n : ℕ} : n ∈ cell N d a ↔ n < N ∧ n % d = a := by
  simp [cell]

theorem cell_nat {N d a : ℕ} (ha : a < d) :
    N / d ≤ (cell N d a).card ∧ (cell N d a).card ≤ N / d + 1 := by
  have hd : 0 < d := by omega
  constructor
  · rw [← card_range (N/d)]
    apply card_le_card_of_injOn (fun i => a+d*i)
    · intro i h
      have he : d * (i+1) ≤ N := (Nat.mul_comm _ _).le.trans ((Nat.le_div_iff_mul_le hd).mp (mem_range.mp h))
      rw [Nat.mul_add, Nat.mul_one] at he
      exact mem_cell.mpr ⟨by dsimp; omega,by simp [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]⟩
    · intro i _ j _ he
      exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel he)
  · rw [← card_range (N/d+1)]
    apply card_le_card_of_injOn (fun n => n/d)
    · intro n hn
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_cell.mp hn).1.le))
    · intro n hn m hm he
      change n/d = m/d at he
      have en := Nat.mod_add_div n d
      have em := Nat.mod_add_div m d
      rw [(mem_cell.mp hn).2,he] at en
      rw [(mem_cell.mp hm).2] at em
      exact en.symm.trans em

theorem cell_bounds {N d a : ℕ} (ha : a < d) :
    (N:ℝ)/d - 1 ≤ (cell N d a).card ∧ ((cell N d a).card:ℝ) ≤ (N:ℝ)/d + 1 := by
  have hd : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  obtain ⟨hl,hh⟩ := cell_nat (N:=N) ha
  have lo : (N:ℝ)/d ≤ ((N/d:ℕ):ℝ)+1 := by
    rw [div_le_iff₀ hd]
    exact_mod_cast (Nat.lt_mul_div_succ N (show 0 < d by omega)).le.trans
      (Nat.mul_comm d (N/d+1)).le
  have hi : ((N/d:ℕ):ℝ) ≤ (N:ℝ)/d := Nat.cast_div_le
  constructor
  · exact (sub_le_iff_le_add.mpr lo).trans (by exact_mod_cast hl)
  · exact le_trans (show ((cell N d a).card:ℝ) ≤ ((N/d:ℕ):ℝ)+1 by exact_mod_cast hh)
      (add_le_add_left hi _)

end UniformSieve

namespace ResidueSwap
open Finset

noncomputable def test {q : ℕ} (χ : DirichletCharacter ℂ q) (S : Finset ℕ) :=
  ∑ n ∈ S, χ (n : ZMod q)

noncomputable def gap (q : ℕ) (A D : Finset ℕ) :=
  ‖test (1 : DirichletCharacter ℂ q) A - test (1 : DirichletCharacter ℂ q) D‖

theorem principal {r : ℕ} (hr : r.Prime) (S : Finset ℕ) :
    test (1 : DirichletCharacter ℂ r) S =
      (S.card:ℂ) - ((S.filter fun n => r ∣ n).card:ℂ) := by
  have h (n : ℕ) : (1 : DirichletCharacter ℂ r) (n : ZMod r) =
      (1:ℂ) - (if r ∣ n then 1 else 0) := by
    have hc : IsUnit (n : ZMod r) ↔ ¬r ∣ n := by
      rw [ZMod.isUnit_iff_coprime,Nat.coprime_comm,hr.coprime_iff_not_dvd]
    by_cases hv : r ∣ n
    · rw [MulChar.map_nonunit _ (mt hc.mp (not_not.mpr hv)),ite_eq_left hv,sub_self]
    · rw [MulChar.one_apply (hc.mpr hv),ite_eq_right hv,sub_zero]
  unfold test
  simp only [h,Finset.sum_sub_distrib,Finset.sum_boole,Finset.sum_const,nsmul_eq_mul,mul_one]

end ResidueSwap

namespace SemiprimeReduction
open Filter Topology Finset Real ResidueSwap
noncomputable section

def smoothScale (C : ℝ) (N : ℕ) := Real.log N ^ C * Real.log N ^ (4:ℕ)
def lower (C : ℝ) (N : ℕ) := Real.sqrt N / smoothScale C N
def upper (C : ℝ) (N : ℕ) := Real.sqrt N * smoothScale C N
def tolerance (C : ℝ) (N : ℕ) := Real.sqrt N * Real.log N ^ C

def central (C : ℝ) (N a : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ p*q = a ∧
    lower C N < p ∧ (q:ℝ) < upper C N

def core (C : ℝ) (N : ℕ) (A : Finset ℕ) : Finset ℕ := by
  classical
  exact A.filter (central C N)

theorem mem_core {C : ℝ} {N a : ℕ} {A : Finset ℕ} :
    a ∈ core C N A ↔ a ∈ A ∧ central C N a := by
  classical
  exact mem_filter

theorem scale_bound (C : ℝ) :
    ∀ᶠ N : ℕ in atTop, (smoothScale C N)^3 ≤ Real.sqrt N := by
  have h : Tendsto (fun N : ℕ => Real.log N ^ ((C+4)*3) / Real.sqrt N) atTop (𝓝 0) := by
    have h' := (isLittleO_log_rpow_rpow_atTop ((C+4)*3) (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero
    simpa [Function.comp_def,Real.sqrt_eq_rpow] using h'.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)),
    eventually_gt_atTop 1] with N hN hn
  have hl := Real.log_pos (show (1:ℝ) < N by exact_mod_cast hn)
  have hs : (smoothScale C N)^3 = Real.log N ^ ((C+4)*3) := by
    have e := Real.rpow_mul_natCast hl.le (C+4) 3
    norm_num at e
    rw [e,Real.rpow_add hl]
    norm_num [smoothScale]
  rw [hs]
  have := (div_lt_iff₀ (by positivity : 0 < Real.sqrt N)).mp hN
  linarith

/-- Above the lower cutoff there is no room for a third prime factor. -/
theorem central_of_large_minFac {C : ℝ} {N a : ℕ} (hn : 2 ≤ a) (ha : a < N)
    (hcomp : ¬a.Prime) (hb : (smoothScale C N)^3 ≤ Real.sqrt N)
    (hy : lower C N < a.minFac) : central C N a := by
  let p := a.minFac
  let q := a/p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have heq : p*q = a := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have hq : 2 ≤ q := by
    rcases lt_or_ge q 2 with h|h
    · interval_cases q
      all_goals simp_all
    · exact h
  have hqd : q ∣ a := ⟨p,(mul_comm _ _).trans heq |>.symm⟩
  have hle : p ≤ q := Nat.minFac_le_of_dvd hq hqd
  have hl := Real.log_pos (show (1:ℝ) < N by exact_mod_cast (show 1 < N by omega))
  have hs : 0 < smoothScale C N := by unfold smoothScale; positivity
  have hroot := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) N)
  have hcub : (N:ℝ) ≤ (lower C N)^3 := by
    unfold lower
    rw [div_pow,le_div_iff₀ (pow_pos hs _)]
    refine le_trans (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)) ?_
    rw [pow_succ,hroot]
  have hqprime : q.Prime := by
    by_contra h
    have hq' := Nat.minFac_sq_le_self (show 0 < q by omega) h
    have hpp : p ≤ q.minFac := Nat.minFac_le_of_dvd
      (Nat.minFac_prime (by omega : q ≠ 1)).two_le ((Nat.minFac_dvd q).trans hqd)
    have hc : p^3 ≤ a := by
      rw [← heq,show p^3 = p * p^2 by ring]
      exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hpp 2).trans hq')
    have hn' : (p:ℝ)^3 < (N:ℝ) := by exact_mod_cast hc.trans_lt ha
    exact (not_lt_of_ge (hcub.trans (pow_le_pow_left₀
      (show 0 ≤ lower C N by unfold lower; positivity) hy.le 3))) hn'
  refine ⟨p,q,hp,hqprime,hle,heq,hy,?_⟩
  have hq' : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hlq : lower C N * q < (N:ℝ) := by
    refine lt_trans (mul_lt_mul_of_pos_right hy hq') ?_
    exact_mod_cast (show a.minFac*q < N from heq.trans_lt ha)
  have hr : 0 < Real.sqrt N := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < N by omega))
  have eq : lower C N * upper C N = (N:ℝ) := by
    unfold lower upper
    rw [← hroot,Real.sqrt_sq hr.le]
    field_simp
  exact lt_of_mul_lt_mul_left (hlq.trans_eq eq.symm) (by unfold lower; positivity)

/-- Only the principal character at each prime is needed for this step. -/
def Pass (C : ℝ) (N : ℕ) (D A : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → (p:ℝ) ≤ Real.sqrt N → gap p A D ≤ tolerance C N

theorem prime_fiber {C : ℝ} {N p : ℕ} {D A : Finset ℕ} (hp : p.Prime)
    (hsmall : (p:ℝ) ≤ Real.sqrt N) (hd : ∀ d ∈ D, d.Prime)
    (he : D.card = A.card) (ht : Pass C N D A) :
    ((A.filter (fun a => p ∣ a)).card:ℝ) ≤ tolerance C N + 1 := by
  let t := (A.filter fun a => p ∣ a).card
  let u := (D.filter fun d => p ∣ d).card
  have hu : u ≤ 1 := by
    have hsub : (D.filter fun d => p ∣ d) ⊆ {p} := by
      intro d h
      obtain ⟨h₁,h₂⟩ := mem_filter.mp h
      exact mem_singleton.mpr (((hd d h₁).eq_one_or_self_of_dvd _ h₂).resolve_left hp.ne_one).symm
    exact (card_le_card hsub).trans (card_singleton _).le
  have hgap := ht p hp hsmall
  unfold gap at hgap
  rw [principal hp,principal hp,he,norm_sub_rev] at hgap
  have eq : (A.card:ℂ) - (u:ℂ) - ((A.card:ℂ)-(t:ℂ)) = (((t:ℝ) - u:ℝ):ℂ) := by
    push_cast; ring
  rw [eq,Complex.norm_real,Real.norm_eq_abs] at hgap
  change (t:ℝ) ≤ _
  have hu' : (u:ℝ) ≤ 1 := by exact_mod_cast hu
  linarith [le_abs_self ((t:ℝ)-u)]

theorem price {C : ℝ} {N : ℕ} (hC : 0 ≤ C) (hl : 1 ≤ Real.log N)
    (hN : (1:ℝ) ≤ N) :
    lower C N ≤ Real.sqrt N ∧
    lower C N * (tolerance C N + 1) ≤ 2*(N:ℝ) / (Real.log N)^4 := by
  have he : 1 ≤ Real.log N ^ C := Real.one_le_rpow hl hC
  have hw : 1 ≤ Real.sqrt N := Real.le_sqrt_of_sq_le (by linarith)
  have ht : 1 ≤ tolerance C N := one_le_mul_of_one_le_of_one_le hw he
  have hs : 1 ≤ smoothScale C N := one_le_mul_of_one_le_of_one_le he (one_le_pow₀ hl)
  have hpos : 0 < smoothScale C N := by linarith
  have hlog : 0 < Real.log N := by linarith
  constructor
  · unfold lower
    exact div_le_self (Real.sqrt_nonneg _) hs
  · have hb : 0 ≤ lower C N := by unfold lower; positivity
    refine (mul_le_mul_of_nonneg_left (by linarith : tolerance C N + 1 ≤ 2*tolerance C N) hb).trans_eq ?_
    unfold lower smoothScale tolerance
    have h := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) N)
    field_simp
    nlinarith

/-- Frozen statement of L-sieve-parity-u4-beurling-capacity-obstruction.
SHA-256 5562b549a1c75afabec00031eae710be01666342342b782b96d11072e8c05a5a -/
def Published : Prop :=
  letI := Classical.propDecidable; ∀ (C0 : ℝ), 0 ≤ C0 → ∃ C H0 : ℝ, 0 < C ∧ Real.exp 4 ≤ H0 ∧ ∀ (H : ℕ) (D_H A_H : Finset ℕ), Even H → H0 ≤ (H : ℝ) → (∀ p ∈ D_H, p.Prime ∧ p < H) → (∀ a ∈ A_H, 2 ≤ a ∧ a < H ∧ ¬ a.Prime) → D_H.card = A_H.card → (let S : Finset ℕ := ((Finset.Ioo 1 H).filter Nat.Prime \ D_H) ∪ A_H; ∀ x ∈ S, ∀ y ∈ S, x + y ≠ H) → (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q : ℝ) ≤ Real.sqrt (H : ℝ) → ‖(∑ a ∈ A_H, χ (a : ZMod q)) - (∑ p ∈ D_H, χ (p : ZMod q))‖ ≤ Real.sqrt (H : ℝ) * (Real.log (H : ℝ)) ^ C0) → (D_H.card : ℝ) ≤ C * (H : ℝ) * (Real.log (Real.log (H : ℝ))) ^ 2 / (Real.log (H : ℝ)) ^ 3

theorem absorb :
    ∀ᶠ n : ℕ in atTop, 2*(n:ℝ)/(Real.log n)^4 ≤
      2*(n:ℝ)*(Real.log (Real.log n))^2/(Real.log n)^3 := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hl.eventually (eventually_ge_atTop 1),
    (Real.tendsto_log_atTop.comp hl).eventually (eventually_ge_atTop 1)] with n h₁ h₂
  change 1 ≤ Real.log n at h₁
  change 1 ≤ Real.log (Real.log n) at h₂
  have hh := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n:=2) h₂) h₁
  have h₀ : 0 < Real.log n := by linarith
  have hbase : 0 ≤ 2*(n:ℝ)/(Real.log n)^4 := by positivity
  refine (le_mul_of_one_le_right hbase hh).trans_eq ?_
  field_simp

end
end SemiprimeReduction

namespace PrimeBand
open Filter Topology Finset Real PrimeWindow
noncomputable section

def primes (t : ℝ) := (⌊t⌋₊).primesLE
def band (y z : ℝ) := primes z \ primes y
def weight (y z : ℝ) := ∑ p ∈ band y z, Real.log p / p

theorem mem_primes {p : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    p ∈ primes x ↔ (p:ℝ) ≤ x ∧ p.Prime := by
  rw [primes, Nat.mem_primesLE,Nat.le_floor_iff hx]

theorem mem_band {p : ℕ} {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    p ∈ band y z ↔ y < p ∧ (p:ℝ) ≤ z ∧ p.Prime := by
  simp only [band,Finset.mem_sdiff,mem_primes hz,mem_primes hy]
  grind

theorem pi_bounds :
    ∀ᶠ t : ℝ in atTop, t/(2*Real.log t) ≤ (primes t).card ∧
      ((primes t).card:ℝ) ≤ 2*t/Real.log t := by
  have hne : ∀ᶠ t : ℝ in atTop, t / Real.log t ≠ 0 := by
    filter_upwards [eventually_gt_atTop 1] with x hx
    exact div_ne_zero (by linarith) (Real.log_pos hx).ne'
  have h := (Asymptotics.isEquivalent_iff_tendsto_one hne).mp Nat.isEquivalent_primeCounting
  filter_upwards [eventually_gt_atTop 1,
    h.eventually (Ioo_mem_nhds (by norm_num : (1:ℝ)/2 < 1) (by norm_num : (1:ℝ) < 2))]
    with t ht h'
  have hp := Real.log_pos ht
  have e := div_pos (by linarith : 0 < t) hp
  change ((⌊t⌋₊.primeCounting:ℝ) / (t / Real.log t)) ∈ Set.Ioo ((1:ℝ)/2) 2 at h'
  unfold primes
  rw [Nat.primesLE_card_eq_primeCounting]
  constructor
  · exact (show t/(2*Real.log t) = (1/2)*(t/Real.log t) by ring).trans_le
      ((lt_div_iff₀ e).mp h'.1).le
  · exact ((div_lt_iff₀ e).mp h'.2).le.trans_eq (by ring)

theorem aux_upper (n : ℕ) (hn : 0 < n) (hb : theta n ≤ 2*(n:ℝ)) :
    aux (n+1) - aux n ≤ 2 * (Real.log ((n:ℝ)+1) - Real.log n) := by
  have h : logSum (n+1) - logSum n = (theta (n+1) - theta n) / ((n:ℝ)+1) := by
    have sub := nested (Nat.le_succ n)
    unfold logSum theta
    rw [← eq_sub_iff_add_eq.mpr (sum_sdiff sub),← eq_sub_iff_add_eq.mpr (sum_sdiff sub),
      Finset.sum_div]
    apply sum_congr rfl
    intro p hp
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hp
    obtain ⟨h₃,h₄⟩ := Nat.mem_primesLE.mp h₁
    have hnot : ¬ p ≤ n := fun e => h₂ (Nat.mem_primesLE.mpr ⟨e,h₄⟩)
    simp [show p = n+1 by omega]
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hp : (0:ℝ) < n+1 := by positivity
  have hlog := Real.log_le_sub_one_of_pos (div_pos hn' hp)
  rw [Real.log_div hn'.ne' hp.ne',
    show (n:ℝ)/(n+1)-1 = -(1/((n:ℝ)+1)) by field_simp; ring] at hlog
  have hdiff : theta n / n - theta n / ((n:ℝ)+1) ≤ 2 / ((n:ℝ)+1) := by
    field_simp
    linarith
  rw [sub_div] at h
  rw [show 2 / ((n:ℝ)+1) = 2 * (1/((n:ℝ)+1)) by ring] at hdiff
  unfold aux
  push_cast
  linarith

theorem log_floor {t : ℝ} (ht : 2 ≤ t) :
    Real.log t - 1 ≤ Real.log ⌊t⌋₊ ∧ Real.log ⌊t⌋₊ ≤ Real.log t := by
  have ht' : (0:ℝ) < t := by linarith
  have hf := Nat.lt_floor_add_one t
  have hp : (0:ℝ) < ⌊t⌋₊ := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos ht' hp)
  rw [Real.log_div ht'.ne' hp.ne'] at h
  have hv : t / ⌊t⌋₊ ≤ (2:ℝ) := (div_le_iff₀ hp).mpr (by linarith)
  exact ⟨by linarith, Real.log_le_log hp (Nat.floor_le ht'.le)⟩

theorem weight_bounds :
    ∃ K : ℝ, 2 ≤ K ∧ ∀ y ≥ K, ∀ z ≥ y,
      (Real.log z - Real.log y)/4 - 3 ≤ weight y z ∧
      weight y z ≤ 2*(Real.log z - Real.log y) + 4 := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp theta_bounds
  refine ⟨(k:ℝ)+2,by simp,?_⟩
  intro y hy z hz
  let a := ⌊y⌋₊
  let b := ⌊z⌋₊
  have ha : 0 < a := Nat.le_floor (by push_cast; linarith)
  have hb : a ≤ b := Nat.floor_mono hz
  have h₁ : k ≤ a := Nat.le_floor (by linarith)
  have h₂ (m : ℕ) (hm : a ≤ m) : 0 ≤ theta m / m ∧ theta m / m ≤ 2 := by
    obtain ⟨l,u⟩ := hk _ (h₁.trans hm)
    exact ⟨div_nonneg (by linarith) (by positivity),
      (div_le_iff₀ (by exact_mod_cast (ha.trans_le hm) : (0:ℝ) < m)).mpr u⟩
  have htel (m : ℕ) (hm : a ≤ m) :
      (Real.log m - Real.log a)/4 ≤ aux m - aux a ∧
      aux m - aux a ≤ 2*(Real.log m - Real.log a) := by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m h ih =>
      have hx := hk m (h₁.trans h)
      push_cast
      constructor
      · linarith [aux_step m (ha.trans_le h) hx.1]
      · linarith [aux_upper m (ha.trans_le h) hx.2]
  have he : weight y z = logSum b - logSum a :=
    eq_sub_iff_add_eq.mpr (sum_sdiff (nested hb))
  have h := htel b hb
  unfold aux at h
  have hy' : 2 ≤ y := by linarith
  have hya : Real.log y - 1 ≤ Real.log a ∧ Real.log a ≤ Real.log y := log_floor hy'
  have hzb : Real.log z - 1 ≤ Real.log b ∧ Real.log b ≤ Real.log z := log_floor (hy'.trans hz)
  rw [he]
  constructor <;> linarith [h₂ a le_rfl,h₂ b hb]

end
end PrimeBand

namespace CapacityUpper
open scoped Topology
open Filter Real Finset SemiprimeReduction PrimeBand
noncomputable section

def sizeScale (x : ℝ) := x * Real.log (Real.log x) / (Real.log x)^2

theorem log_lower {N : ℕ} {C : ℝ} (hN : 1 < (N:ℝ)) :
    Real.log (lower C N) = Real.log N / 2 - (C+4) * Real.log (Real.log N) := by
  have h := Real.log_pos hN
  have hn : (0:ℝ) < N := by linarith
  unfold lower smoothScale
  rw [Real.log_div (by positivity) (by positivity), Real.log_sqrt hn.le,
    Real.log_mul (by positivity) (by positivity),Real.log_rpow h,Real.log_pow]
  push_cast
  ring

theorem lower_wide (C : ℝ) :
    ∀ᶠ N : ℕ in atTop, Real.log N / 3 ≤ Real.log (lower C N) := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have he : Tendsto (fun N : ℕ => (C+4) * Real.log (Real.log N) / Real.log N)
      atTop (𝓝 0) := by
    simpa [Function.comp_def, mul_div_assoc] using
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hg).const_mul (C+4)
  filter_upwards [he.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/6)),
    eventually_gt_atTop 1] with N h hN
  have hn : (1:ℝ) < N := by exact_mod_cast hN
  rw [log_lower hn]
  linarith [(div_lt_iff₀ (Real.log_pos hn)).mp h]

theorem lower_grows (C : ℝ) : Tendsto (lower C) atTop atTop := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [hg.eventually (eventually_ge_atTop (3*Real.log (max b 2))),
     lower_wide C,eventually_gt_atTop 1] with N h h₁ h₂
  have hn : (1:ℝ) < N := by exact_mod_cast h₂
  have hl := Real.log_pos hn
  have hpos : 0 < lower C N := by unfold lower smoothScale; positivity
  have hmax : (0:ℝ) < max b 2 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  change 3*Real.log (max b 2) ≤ Real.log N at h
  exact le_trans (le_max_left b 2) ((Real.log_le_log_iff hmax hpos).mp (by linarith))

end
end CapacityUpper

namespace SwapAveraging
open Finset

def original (N : ℕ) := (Ioo 1 N).filter Nat.Prime
def Shape (N : ℕ) (D A : Finset ℕ) : Prop :=
  (∀ p ∈ D, p.Prime ∧ p < N) ∧
  (∀ a ∈ A, 2 ≤ a ∧ a < N ∧ ¬a.Prime) ∧ D.card = A.card ∧
  (let S := (original N \ D) ∪ A
   ∀ x ∈ S, ∀ y ∈ S, x+y ≠ N)

end SwapAveraging

namespace PrimitiveTests
open Finset SwapAveraging

theorem shape_pair (N : ℕ) (D A : Finset ℕ) :
    (letI := Classical.propDecidable
     let S := ((Finset.Ioo 1 N).filter Nat.Prime \ D) ∪ A
     ∀ x ∈ S, ∀ y ∈ S, x + y ≠ N) ↔
    (let S := (original N \ D) ∪ A
     ∀ x ∈ S, ∀ y ∈ S, x + y ≠ N) := by
  have heq : (letI := Classical.propDecidable; ((Finset.Ioo 1 N).filter Nat.Prime \ D) ∪ A) =
      (original N \ D) ∪ A := by
    unfold original
    congr 3 <;> exact Subsingleton.elim _ _
  dsimp only
  rw [heq]

end PrimitiveTests

namespace CharacterTransfer
open Finset Real ResidueSwap SemiprimeReduction SwapAveraging
noncomputable section

def Tests (C : ℝ) (N : ℕ) (D A : Finset ℕ) : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q:ℝ) ≤ Real.sqrt N →
    ‖test χ A - test χ D‖ ≤ tolerance C N

theorem pass {C : ℝ} {N : ℕ} {D A : Finset ℕ} (ht : Tests C N D A) :
    Pass C N D A := by
  intro p hp hq
  have : NeZero p := ⟨hp.ne_zero⟩
  exact ht p 1 hq

def fiber (q r : ℕ) (S : Finset ℕ) := S.filter (fun n => n % q = r)

theorem orthogonal {q r : ℕ} [NeZero q] (hr : r < q) (hc : r.Coprime q)
    (S : Finset ℕ) :
    ∑ χ : DirichletCharacter ℂ q, χ (r : ZMod q)⁻¹ * test χ S =
      (q.totient:ℂ) * ((fiber q r S).card:ℂ) := by
  unfold test fiber
  simp_rw [mul_sum]
  rw [sum_comm]
  have h (n : ℕ) :
      ∑ χ : DirichletCharacter ℂ q, χ (r : ZMod q)⁻¹ * χ (n : ZMod q) =
        if n % q = r then (q.totient:ℂ) else 0 := by
    rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ
      ((ZMod.isUnit_iff_coprime r q).mpr hc)]
    have he : (r : ZMod q) = (n : ZMod q) ↔ n % q = r := by
      rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt hr,eq_comm]
    simp only [he]
  simp_rw [h]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]

theorem unit_discrepancy {q r : ℕ} [NeZero q] {D A : Finset ℕ} {B : ℝ}
    (hr : r < q) (hc : r.Coprime q)
    (ht : ∀ χ : DirichletCharacter ℂ q, ‖test χ A - test χ D‖ ≤ B) :
    |((fiber q r A).card:ℝ) - ((fiber q r D).card:ℝ)| ≤ B := by
  have h (χ : DirichletCharacter ℂ q) :
      ‖χ (r : ZMod q)⁻¹ * (test χ A - test χ D)‖ ≤ B := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (ht χ)
  have hw := (norm_sum_le univ (fun χ : DirichletCharacter ℂ q =>
    χ (r : ZMod q)⁻¹ * (test χ A - test χ D))).trans
      (sum_le_sum (s:=univ) (fun χ _ => h χ))
  have he : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  simp_rw [mul_sub] at hw
  rw [sum_sub_distrib,orthogonal hr hc,orthogonal hr hc,← mul_sub,
    sum_const,card_univ,he,nsmul_eq_mul,norm_mul,Complex.norm_natCast] at hw
  have hcast (a b : ℕ) : ‖(a:ℂ) - b‖ = |(a:ℝ) - b| := by
    rw [← Real.norm_eq_abs,← Complex.norm_real]
    push_cast
    rfl
  rw [hcast] at hw
  exact le_of_mul_le_mul_left hw (by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q))

theorem nonunit_subset {p q r : ℕ} (hd : p ∣ r) (hq : p ∣ q) (S : Finset ℕ) :
    fiber q r S ⊆ S.filter (fun n => p ∣ n) := by
  intro n hn
  obtain ⟨hm,he⟩ := mem_filter.mp hn
  refine mem_filter.mpr ⟨hm,?_⟩
  have h : p ∣ n % q := by rwa [he]
  exact (Nat.mod_add_div n q) ▸ (dvd_add h (dvd_mul_of_dvd_left hq (n/q)))

theorem discrepancy {C : ℝ} {N : ℕ} {D A : Finset ℕ} (hs : Shape N D A)
    (ht : Tests C N D A) {q r : ℕ} (hq : 0 < q) (hb : (q:ℝ) ≤ Real.sqrt N)
    (hr : r < q) :
    |((fiber q r D).card:ℝ) - ((fiber q r A).card:ℝ)| ≤ tolerance C N + 1 := by
  have : NeZero q := ⟨hq.ne'⟩
  have hB := (norm_nonneg _).trans (ht q 1 hb)
  by_cases hc : r.Coprime q
  · rw [abs_sub_comm]
    exact (unit_discrepancy hr hc (fun χ => ht q χ hb)).trans (by linarith)
  obtain ⟨p,hp,hpr,hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hle : (p:ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd hq hpq
  have ha : ((fiber q r A).card:ℝ) ≤ tolerance C N + 1 :=
    (Nat.cast_le.mpr (card_le_card (nonunit_subset hpr hpq A))).trans
      (prime_fiber hp (hle.trans hb) (fun d hd => (hs.1 d hd).1) hs.2.2.1 (pass ht))
  have hsub : fiber q r D ⊆ {p} := by
    intro d hd
    obtain ⟨h₁,h₂⟩ := mem_filter.mp (nonunit_subset hpr hpq D hd)
    exact mem_singleton.mpr (((hs.1 d h₁).1.eq_one_or_self_of_dvd _ h₂).resolve_left
      hp.ne_one).symm
  have hd : ((fiber q r D).card:ℝ) ≤ 1 := by
    exact_mod_cast (card_le_card hsub).trans_eq (card_singleton _)
  exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) (fiber q r D).card],
    by linarith [Nat.cast_nonneg (α:=ℝ) (fiber q r A).card]⟩

end
end CharacterTransfer

namespace PeriodicSieve
open Finset Real CharacterTransfer SemiprimeReduction SwapAveraging
noncomputable section

def PeriodicAt (q : ℕ) (g : ℕ → ℝ) : Prop :=
  ∀ n m : ℕ, n ≡ m [MOD q] → g n = g m

def mean (q : ℕ) (g : ℕ → ℝ) := (∑ r ∈ range q, g r) / q

theorem by_class {q : ℕ} (hq : 0 < q) {g : ℕ → ℝ} (hg : PeriodicAt q g)
    (S : Finset ℕ) :
    ∑ n ∈ S, g n = ∑ r ∈ range q, (fiber q r S).card * g r := by
  have hm : ∀ n ∈ S, n % q ∈ range q := fun n _ => mem_range.mpr (Nat.mod_lt n hq)
  rw [← sum_fiberwise_of_maps_to (g:=fun n => n % q) hm]
  refine sum_congr rfl (fun r hr => ?_)
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro n hn
  exact hg n r ((mem_filter.mp hn).2.trans (Nat.mod_eq_of_lt (mem_range.mp hr)).symm)

theorem component_transfer {C : ℝ} {N q : ℕ} {D A : Finset ℕ} (hs : Shape N D A)
    (ht : Tests C N D A) (hq : 0 < q) (hb : (q:ℝ) ≤ Real.sqrt N)
    {g : ℕ → ℝ} (hg : PeriodicAt q g) {M : ℝ} (hu : ∀ n, |g n| ≤ M) :
    (∑ n ∈ D, g n) - (∑ n ∈ A, g n) ≤ (q:ℝ) * ((tolerance C N + 1) * M) := by
  rw [by_class hq hg,by_class hq hg,← sum_sub_distrib]
  have h (r : ℕ) (hr : r ∈ range q) :
      (fiber q r D).card * g r - (fiber q r A).card * g r ≤ (tolerance C N+1)*M := by
    rw [← sub_mul]
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul (discrepancy hs ht hq hb (mem_range.mp hr)) (hu r) (abs_nonneg _)
        ((abs_nonneg _).trans (discrepancy hs ht hq hb (mem_range.mp hr))))
  simpa using sum_le_sum h

theorem mean_mul {p q : ℕ} (hq : 0 < q) (hc : p.Coprime q)
    {g : ℕ → ℝ} (hg : PeriodicAt q g) :
    mean q (fun r => g (p*r)) = mean q g := by
  let F := fun r => p*r % q
  have hinj : Set.InjOn F ↑(range q) := by
    intro x hx y hy he
    have hh : x ≡ y [MOD q] := Nat.ModEq.cancel_left_of_coprime hc.symm he
    exact (Nat.mod_eq_of_lt (mem_range.mp hx)).symm.trans
      (Eq.trans hh (Nat.mod_eq_of_lt (mem_range.mp hy)))
  have he : (range q).image F = range q := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr ?_) (card_image_of_injOn hinj).ge
    exact fun x _ => mem_range.mpr (Nat.mod_lt _ hq)
  unfold mean
  congr 1
  calc
    _ = ∑ r ∈ range q, g (F r) := sum_congr rfl fun r _ =>
      hg _ _ (Nat.mod_mod _ _).symm
    _ = ∑ r ∈ (range q).image F, g r := (sum_image hinj).symm
    _ = _ := by rw [he]

theorem mean_bound {q : ℕ} (hq : 0 < q) {g : ℕ → ℝ}
    (hg : PeriodicAt q g) {M : ℝ} (hu : ∀ n, |g n| ≤ M) (R : ℕ) :
    ∑ n ∈ range R, g n ≤ (R:ℝ) * mean q g + (q:ℝ)*M := by
  have h (r : ℕ) (hr : r ∈ range q) :
      (fiber q r (range R)).card * g r ≤ ((R:ℝ)/q)*g r + M := by
    have hh := UniformSieve.cell_bounds (N:=R) (mem_range.mp hr)
    change (R:ℝ)/q-1 ≤ (fiber q r (range R)).card ∧
      ((fiber q r (range R)).card:ℝ) ≤ (R:ℝ)/q+1 at hh
    rw [← sub_le_iff_le_add',← sub_mul]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr
      ⟨by linarith [hh.1],by linarith [hh.2]⟩)).trans (hu r)
  rw [by_class hq hg]
  refine (sum_le_sum h).trans_eq ?_
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,mean]
  ring

structure Kernel (Q : ℕ) where
  term : ℕ → ℕ → ℝ
  periodic : ∀ q ∈ Icc 1 Q, PeriodicAt q (term q)
  bound : ∀ q ∈ Icc 1 Q, ∀ n, |term q n| ≤ (Q:ℝ)^2
  positive : ∀ n, 0 ≤ ∑ q ∈ Icc 1 Q, term q n

namespace Kernel
variable {Q : ℕ} (k : Kernel Q)

def weight (n : ℕ) := ∑ q ∈ Icc 1 Q, k.term q n
def energy := ∑ q ∈ Icc 1 Q, mean q (k.term q)

theorem transfer {C : ℝ} {N : ℕ} {D A : Finset ℕ}
    (hs : Shape N D A) (ht : Tests C N D A) (hb : (Q:ℝ) ≤ Real.sqrt N) :
    ∑ n ∈ D, k.weight n ≤ (∑ n ∈ A, k.weight n) +
      (Q:ℝ)^4 * (tolerance C N + 1) := by
  have h (q : ℕ) (hq : q ∈ Icc 1 Q) :
      (∑ n ∈ D, k.term q n) - (∑ n ∈ A, k.term q n) ≤
        (Q:ℝ)*((tolerance C N+1)*(Q:ℝ)^2) := by
    have hq' : (q:ℝ) ≤ Q := by exact_mod_cast (mem_Icc.mp hq).2
    have hB := (norm_nonneg _).trans (ht 1 1 (by
      have h1 : (1:ℝ) ≤ q := by exact_mod_cast (mem_Icc.mp hq).1
      simpa using h1.trans (hq'.trans hb)))
    exact (component_transfer hs ht (mem_Icc.mp hq).1 (hq'.trans hb) (k.periodic q hq)
      (k.bound q hq)).trans (mul_le_mul_of_nonneg_right hq' (by positivity))
  unfold weight
  rw [sum_comm,sum_comm (s:=A),← sub_le_iff_le_add',← sum_sub_distrib]
  refine (sum_le_sum h).trans_eq ?_
  rw [sum_const,nsmul_eq_mul]
  simp
  ring

theorem progression {p : ℕ} (hp : p.Prime) (hle : Q < p) (R : ℕ) :
    ∑ r ∈ range R, k.weight (p*r) ≤ (R:ℝ) * k.energy + (Q:ℝ)^4 := by
  have h (q : ℕ) (hq : q ∈ Icc 1 Q) :
      ∑ r ∈ range R, k.term q (p*r) ≤ (R:ℝ) * mean q (k.term q) + (Q:ℝ)*(Q:ℝ)^2 := by
    obtain ⟨hq₁,hq₂⟩ := mem_Icc.mp hq
    have hc : p.Coprime q :=
      hp.coprime_iff_not_dvd.mpr (fun hd => (not_le.mpr (hq₂.trans_lt hle))
        (Nat.le_of_dvd hq₁ hd))
    have hg : PeriodicAt q (fun r => k.term q (p*r)) :=
      fun _ _ hn => k.periodic q hq _ _ (hn.mul_left p)
    have hm := mean_bound hq₁ hg (fun r => k.bound q hq (p*r)) R
    rw [mean_mul hq₁ hc (k.periodic q hq)] at hm
    exact hm.trans (by gcongr)
  unfold weight
  rw [sum_comm]
  refine (sum_le_sum h).trans_eq ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,energy]
  simp
  ring

end Kernel
end
end PeriodicSieve

namespace WeightedCore
open Finset Real SemiprimeReduction PeriodicSieve PrimeBand
noncomputable section

theorem band_size {y t : ℝ} (ht : 0 ≤ t) :
    ((band y t).card:ℝ) ≤ t := by
  have hs : band y t ⊆ Icc 1 ⌊t⌋₊ := by
    intro p hp
    obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp hp).1
    exact mem_Icc.mpr ⟨hpr.pos,hle⟩
  have hc : (band y t).card ≤ ⌊t⌋₊ := by simpa using card_le_card hs
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le ht)

theorem cover {N : ℕ} {y : ℝ} {S : Finset ℕ} (hy : 0 < y)
    (hS : ∀ a ∈ S, ∃ p r : ℕ, p.Prime ∧ p ≤ r ∧ p*r = a ∧ y < p ∧ a ≤ N)
    (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    ∑ a ∈ S, f a ≤ ∑ p ∈ band y (Real.sqrt N), ∑ r ∈ range (N/p+1), f (p*r) := by
  choose! p r hp using hS
  let F := fun a => (⟨p a,r a⟩ : (_ : ℕ) × ℕ)
  have hi : Set.InjOn F ↑S := by
    intro a ha b hb h
    have he := congrArg (fun t : (_ : ℕ) × ℕ => t.1*t.2) h
    exact (hp a ha).2.2.1.symm.trans (he.trans (hp b hb).2.2.1)
  rw [sum_sigma' (band y (Real.sqrt N)) (fun p => range (N/p+1)) (fun p r => f (p*r))]
  refine sum_le_sum_of_injOn F hi ?_ ?_ (fun _ _ _ => hf _)
  · apply image_subset_iff.mpr
    intro a ha
    obtain ⟨hpr,hle,he,hlo,hu⟩ := hp a ha
    have hm : p a*r a ≤ N := he.trans_le hu
    have hsq : p a^2 ≤ N := by
      rw [pow_two]
      exact (Nat.mul_le_mul_left _ hle).trans hm
    have hb : p a ∈ band y (Real.sqrt N) := (mem_band hy.le (Real.sqrt_nonneg _)).mpr
      ⟨hlo,Real.le_sqrt_of_sq_le (by exact_mod_cast hsq),hpr⟩
    exact mem_sigma.mpr ⟨hb,mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.le_div_iff_mul_le hpr.pos).mpr ((Nat.mul_comm _ _).trans_le hm)))⟩
  · intro a ha
    exact (congrArg f (hp a ha).2.2.1).symm.le

theorem core_bound {N Q : ℕ} {A : Finset ℕ} {U E : ℝ} (k : Kernel Q)
    (hN : (1:ℝ) < N) (hy : (Q:ℝ) ≤ lower U N) (hy' : 0 < lower U N)
    (hl : Real.log N/3 ≤ Real.log (lower U N))
    (ha : ∀ a ∈ A, 2 ≤ a ∧ a < N ∧ ¬a.Prime)
    (hE : 0 ≤ E) (he : k.energy ≤ E) :
    ∑ a ∈ core U N A, k.weight a ≤
      (6*(N:ℝ)/Real.log N)*E*PrimeBand.weight (lower U N) (Real.sqrt N) +
      Real.sqrt N*(Q:ℝ)^4 := by
  let B := band (lower U N) (Real.sqrt N)
  have hcov : ∀ a ∈ core U N A, ∃ p r : ℕ, p.Prime ∧ p ≤ r ∧ p*r = a ∧
      lower U N < p ∧ a ≤ N := by
    intro a h
    obtain ⟨hm,p,r,hp,_,hpr,heq,hlo,_⟩ := mem_core.mp h
    exact ⟨p,r,hp,hpr,heq,hlo,(ha a hm).2.1.le⟩
  refine (cover hy' hcov k.weight k.positive).trans ?_
  have hlog := Real.log_pos hN
  have row (p : ℕ) (hp : p ∈ B) :
      ∑ r ∈ range (N/p+1), k.weight (p*r) ≤
        (6*(N:ℝ)/Real.log N)*E*(Real.log p/p) + (Q:ℝ)^4 := by
    obtain ⟨hlo,hup,hpr⟩ := (mem_band hy'.le (Real.sqrt_nonneg _)).mp hp
    have hp' : (0:ℝ) < p := hy'.trans hlo
    have hQ : Q < p := by exact_mod_cast hy.trans_lt hlo
    refine (k.progression hpr hQ _).trans (add_le_add_left ?_ _)
    have hpN : (p:ℝ) ≤ N := hup.trans ((Real.sqrt_le_iff).mpr
      ⟨by positivity,by nlinarith⟩)
    have hR : ((N/p+1:ℕ):ℝ) ≤ 2*N/p := by
      rw [Nat.cast_add,Nat.cast_one]
      have hh : (1:ℝ) ≤ (N:ℝ)/p := (one_le_div hp').mpr hpN
      rw [mul_div_assoc]
      linarith [Nat.cast_div_le (α:=ℝ) (m:=N) (n:=p)]
    refine (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)).trans ?_
    rw [mul_right_comm (6*(N:ℝ)/Real.log N)]
    refine mul_le_mul_of_nonneg_right (hR.trans ?_) hE
    have hpL := hl.trans (Real.log_le_log hy' hlo.le)
    field_simp
    linarith
  refine (sum_le_sum row).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (band_size (y:=lower U N) (Real.sqrt_nonneg _)) (by positivity))

/-- Use a wider strip U than the test exponent C to pay for the moment of the weight. -/
theorem outside {N : ℕ} {C U : ℝ} {D A : Finset ℕ}
    (hs : SwapAveraging.Shape N D A) (ht : CharacterTransfer.Tests C N D A)
    (h₁ : lower U N ≤ Real.sqrt N) (hl : 1 ≤ Real.log N)
    (hb : (smoothScale U N)^3 ≤ Real.sqrt N) :
    ((A \ core U N A).card:ℝ) ≤ lower U N * (tolerance C N + 1) := by
  have ha := hs.2.1
  have hd : ∀ d ∈ D, d.Prime := fun d h => (hs.1 d h).1
  have he := hs.2.2.1
  let y := ⌊lower U N⌋₊
  let s := y.primesLE
  let f := fun p => A.filter (fun a => p ∣ a)
  have cover : A ⊆ core U N A ∪ s.biUnion f := by
    intro n h
    obtain ⟨h₂',h₃,h₄⟩ := ha n h
    by_cases hy : lower U N < n.minFac
    · exact mem_union_left _ (mem_core.mpr ⟨h,central_of_large_minFac h₂' h₃ h₄ hb hy⟩)
    · have hp : n.minFac ∈ s :=
        Nat.mem_primesLE.mpr ⟨Nat.le_floor (le_of_not_gt hy),Nat.minFac_prime (by omega)⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨_,hp,mem_filter.mpr ⟨h,Nat.minFac_dvd _⟩⟩)
  have hlow : 0 ≤ lower U N := by
    have : 0 < Real.log N := by linarith
    unfold lower smoothScale
    positivity
  have hy : (y:ℝ) ≤ lower U N := Nat.floor_le hlow
  have hcard : s.card ≤ y := by
    have hsub : s ⊆ Icc 1 y := by
      intro p hp
      exact mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.pos,(Nat.mem_primesLE.mp hp).1⟩
    simpa using card_le_card hsub
  have hsum : (∑ p ∈ s, ((f p).card : ℝ)) ≤ lower U N * (tolerance C N + 1) := by
    calc
      _ ≤ ∑ _p ∈ s, (tolerance C N + 1) := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hle,hp'⟩ := Nat.mem_primesLE.mp hp
        have hle' : (p:ℝ) ≤ y := by exact_mod_cast hle
        exact prime_fiber hp' (hle'.trans (hy.trans h₁)) hd he (CharacterTransfer.pass ht)
      _ = (s.card:ℝ) * (tolerance C N + 1) := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
          ((show (s.card:ℝ) ≤ y by exact_mod_cast hcard).trans hy)
          (by have : 0 < Real.log N := by linarith
              unfold tolerance; positivity)
  have hsub : A \ core U N A ⊆ s.biUnion f := by
    intro a h
    obtain ⟨ha,hc⟩ := mem_sdiff.mp h
    exact (mem_union.mp (cover ha)).resolve_left hc
  have hh := (card_le_card hsub).trans card_biUnion_le
  exact le_trans (by exact_mod_cast hh : ((A \ core U N A).card:ℝ) ≤
    ∑ p ∈ s, ((f p).card : ℝ)) hsum

theorem outside_weight {N Q : ℕ} {C U : ℝ} {D A : Finset ℕ} (k : Kernel Q)
    (hs : SwapAveraging.Shape N D A) (ht : CharacterTransfer.Tests C N D A)
    (h₁ : lower U N ≤ Real.sqrt N) (hl : 1 ≤ Real.log N)
    (hb : (smoothScale U N)^3 ≤ Real.sqrt N) :
    ∑ n ∈ A \ core U N A, k.weight n ≤ Real.sqrt (lower U N * (tolerance C N + 1) *
      ∑ n ∈ range N, (k.weight n)^2) := by
  let S := A \ core U N A
  have hsub : S ⊆ range N := by
    intro n hn
    exact mem_range.mpr (hs.2.1 n (mem_sdiff.mp hn).1).2.1
  have hh := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) k.weight
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hh
  apply Real.le_sqrt_of_sq_le
  refine hh.trans ?_
  have hsize := outside hs ht h₁ hl hb
  exact mul_le_mul hsize (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _))
    (sum_nonneg (fun _ _ => sq_nonneg _)) ((Nat.cast_nonneg _).trans hsize)

end
end WeightedCore

namespace PairedBound
open Finset Real SemiprimeReduction CharacterTransfer SwapAveraging PeriodicSieve
noncomputable section

def paired (N : ℕ) (S : Finset ℕ) := S.filter (fun d => (N-d).Prime)
def representations (N : ℕ) := paired N (original N)

def Majorizes {Q : ℕ} (N : ℕ) (k : Kernel Q) : Prop :=
  ∀ d : ℕ, d.Prime → d < N → (N-d).Prime → Q < d → Q < N-d → 1 ≤ k.weight d

theorem pair_cover {N : ℕ} {D A : Finset ℕ} (hs : Shape N D A) :
    (representations N).card ≤ 2 * (paired N D).card := by
  have hsub : representations N ⊆ paired N D ∪ (paired N D).image (fun d => N-d) := by
    intro p hp
    obtain ⟨hm,hq⟩ := mem_filter.mp hp
    obtain ⟨hp',hpr⟩ := mem_filter.mp hm
    have hlt := (mem_Ioo.mp hp').2
    have he : N-(N-p) = p := by omega
    have hq' : N-p ∈ original N :=
      mem_filter.mpr ⟨mem_Ioo.mpr ⟨hq.one_lt,by have := hpr.pos; omega⟩,hq⟩
    by_cases h : p ∈ D
    · exact mem_union_left _ (mem_filter.mpr ⟨h,hq⟩)
    have hd : N-p ∈ D := by
      by_contra hn
      exact hs.2.2.2 p (mem_union_left _ (mem_sdiff.mpr ⟨hm,h⟩)) (N-p)
        (mem_union_left _ (mem_sdiff.mpr ⟨hq',hn⟩)) (by omega)
    exact mem_union_right _ (mem_image.mpr ⟨N-p,mem_filter.mpr ⟨hd,by rw [he]; exact hpr⟩,he⟩)
  rw [two_mul]
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left
    card_image_le _))

theorem paired_le {N Q : ℕ} {D A : Finset ℕ} {k : Kernel Q}
    (hs : Shape N D A) (hk : Majorizes N k) :
    ((paired N D).card:ℝ) ≤ 2*(Q:ℝ) + ∑ d ∈ D, k.weight d := by
  let F := paired N D
  let G := F.filter (fun d => Q < d ∧ Q < N-d)
  have hsml : F ⊆ Icc 1 Q ∪ (Icc 1 Q).image (fun d => N-d) ∪ G := by
    intro d hd
    obtain ⟨hm,hq⟩ := mem_filter.mp hd
    obtain ⟨hpr,hlt⟩ := hs.1 d hm
    by_cases hs₁ : Q < d
    · by_cases hs₂ : Q < N-d
      · exact mem_union_right _ (mem_filter.mpr ⟨hd,hs₁,hs₂⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨N-d,
          mem_Icc.mpr ⟨hq.pos,le_of_not_gt hs₂⟩,by omega⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_Icc.mpr ⟨hpr.pos,le_of_not_gt hs₁⟩))
  have hsz : F.card ≤ 2*Q + G.card := by
    refine (card_le_card hsml).trans ((card_union_le _ _).trans (Nat.add_le_add_right ?_ _))
    refine (card_union_le _ _).trans ((Nat.add_le_add_left card_image_le _).trans ?_)
    simp [two_mul]
  have hg : G ⊆ D := fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
  have hsum : (G.card:ℝ) ≤ ∑ d ∈ D, k.weight d := by
    have hh : ∑ _d ∈ G, (1:ℝ) ≤ ∑ d ∈ G, k.weight d := by
      refine sum_le_sum (fun d hd => ?_)
      obtain ⟨hm,h₁,h₂⟩ := mem_filter.mp hd
      have hp := hs.1 d (hg hd)
      exact hk d hp.1 hp.2 (mem_filter.mp hm).2 h₁ h₂
    simpa using hh.trans (sum_le_sum_of_subset_of_nonneg hg (fun n _ _ => k.positive n))
  exact le_trans (by exact_mod_cast hsz : (F.card:ℝ) ≤ 2*(Q:ℝ)+G.card)
    (add_le_add le_rfl hsum)

/-- All quantities are finite. No asymptotic sieve hypothesis appears here. -/
theorem weighted_bound {N Q : ℕ} {C U E : ℝ} {D A : Finset ℕ} {k : Kernel Q}
    (hs : Shape N D A) (ht : Tests C N D A)
    (hN : (1:ℝ) < N) (hlog : 1 ≤ Real.log N)
    (hy : (Q:ℝ) ≤ lower U N) (hy' : 0 < lower U N)
    (hhi : lower U N ≤ Real.sqrt N)
    (hl : Real.log N/3 ≤ Real.log (lower U N))
    (hb : (smoothScale U N)^3 ≤ Real.sqrt N)
    (hE : 0 ≤ E) (he : k.energy ≤ E) :
    2*(Q:ℝ) + (∑ d ∈ D, k.weight d) ≤ 2*(Q:ℝ) +
      (Real.sqrt (lower U N * (tolerance C N + 1) *
        ∑ n ∈ range N, (k.weight n)^2) +
      ((6*(N:ℝ)/Real.log N)*E*PrimeBand.weight (lower U N) (Real.sqrt N) +
       Real.sqrt N*(Q:ℝ)^4) + (Q:ℝ)^4 * (tolerance C N + 1)) := by
  refine add_le_add le_rfl
    ((k.transfer hs ht (hy.trans hhi)).trans (add_le_add ?_ le_rfl))
  have hsub : core U N A ⊆ A := fun _ h => (mem_core.mp h).1
  rw [← sum_sdiff hsub]
  exact add_le_add (WeightedCore.outside_weight k hs ht hhi hlog hb)
    (WeightedCore.core_bound k hN hy hy' hl hs.2.1 hE he)

theorem finite_bound {N Q : ℕ} {C U E : ℝ} {D A : Finset ℕ} {k : Kernel Q}
    (hs : Shape N D A) (ht : Tests C N D A) (hk : Majorizes N k)
    (hN : (1:ℝ) < N) (hlog : 1 ≤ Real.log N)
    (hy : (Q:ℝ) ≤ lower U N) (hy' : 0 < lower U N)
    (hhi : lower U N ≤ Real.sqrt N)
    (hl : Real.log N/3 ≤ Real.log (lower U N))
    (hb : (smoothScale U N)^3 ≤ Real.sqrt N)
    (hE : 0 ≤ E) (he : k.energy ≤ E) :
    ((paired N D).card:ℝ) ≤ 2*(Q:ℝ) +
      (Real.sqrt (lower U N * (tolerance C N + 1) *
        ∑ n ∈ range N, (k.weight n)^2) +
      ((6*(N:ℝ)/Real.log N)*E*PrimeBand.weight (lower U N) (Real.sqrt N) +
       Real.sqrt N*(Q:ℝ)^4) + (Q:ℝ)^4 * (tolerance C N + 1)) := by
  exact (paired_le hs hk).trans
    (weighted_bound hs ht hN hlog hy hy' hhi hl hb hE he)

end
end PairedBound

namespace PairedAsymptotic
open Finset Real Filter SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve PairedBound
noncomputable section

def scale (N : ℕ) : ℝ :=
  (N:ℝ) * (Real.log (Real.log N))^2 / (Real.log N)^3

/-- The kernel may depend on N. It is independent of the swap. -/
def Supply : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ᶠ N : ℕ in atTop, Even N →
    ∃ (Q : ℕ) (k : Kernel Q), (Q:ℝ)^8 ≤ Real.sqrt N ∧
      Majorizes N k ∧
      k.energy ≤ M * Real.log (Real.log N) / (Real.log N)^2 ∧
      ∑ n ∈ range N, (k.weight n)^2 ≤ (N:ℝ)*(Real.log N)^256

theorem wide_cut {N Q : ℕ} {U : ℝ} (hU : 0 ≤ U) (hl : 1 ≤ Real.log N)
    (hQ : (Q:ℝ)^8 ≤ Real.sqrt N) (hb : (smoothScale U N)^3 ≤ Real.sqrt N) :
    (Q:ℝ)^4 ≤ lower U N := by
  have h₁ : 1 ≤ smoothScale U N :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hl hU) (one_le_pow₀ hl)
  have hs : (smoothScale U N)^2 ≤ Real.sqrt N :=
    (pow_le_pow_right₀ h₁ (by decide : 2 ≤ 3)).trans hb
  rw [lower,le_div_iff₀ (by linarith : 0 < smoothScale U N)]
  have hm := mul_le_mul hQ hs (sq_nonneg _) (Real.sqrt_nonneg _)
  rw [show (Q:ℝ)^8 = ((Q:ℝ)^4)^2 by ring,← mul_pow,← pow_two] at hm
  exact le_of_sq_le_sq hm (Real.sqrt_nonneg _)

theorem tail_cost {C : ℝ} {N : ℕ} (hC : 0 ≤ C)
    (hl : 1 ≤ Real.log N) (hn : (1:ℝ) ≤ N) {S : ℝ}
    (hS : S ≤ (N:ℝ)*(Real.log N)^256) :
    Real.sqrt (lower (C+260) N * (tolerance C N + 1) * S) ≤
       2*(N:ℝ) / (Real.log N)^4 := by
  have hp : 0 < Real.log N := by linarith
  have hbase := (price hC hl hn).2
  have hshift : lower (C+260) N = lower C N / (Real.log N)^260 := by
    unfold lower smoothScale
    rw [Real.rpow_add hp]
    norm_num
    ring
  rw [hshift]
  refine (Real.sqrt_le_iff).mpr ⟨by positivity,?_⟩
  have h₀ : 0 ≤ lower C N := by unfold lower smoothScale; positivity
  have h1 : 0 ≤ tolerance C N := by unfold tolerance; positivity
  calc
    _ ≤ lower C N / (Real.log N)^260 * (tolerance C N + 1) *
       ((N:ℝ)*(Real.log N)^256) := mul_le_mul_of_nonneg_left hS (by positivity)
    _ = (lower C N * (tolerance C N + 1)) * (N/(Real.log N)^4) := by field_simp
    _ ≤ (2*(N:ℝ) / (Real.log N)^4) * (N/(Real.log N)^4) :=
      mul_le_mul_of_nonneg_right hbase (by positivity)
    _ ≤ _ := by
      rw [sq]
      gcongr
      linarith [Nat.cast_nonneg (α:=ℝ) N]

theorem overhead {C U : ℝ} {N Q : ℕ} (hC : 0 ≤ C) (hCU : C ≤ U)
    (hl : 1 ≤ Real.log N) (hn : (1:ℝ) ≤ N) (hc : (Q:ℝ)^4 ≤ lower U N) :
    2*(Q:ℝ) + Real.sqrt N*(Q:ℝ)^4 + (Q:ℝ)^4 * (tolerance C N + 1)
      ≤ 8*(N:ℝ)/(Real.log N)^4 := by
  have hp := (price (hC.trans hCU) hl hn).2
  have hl' : 0 < Real.log N := by linarith
  have h₁ : Real.sqrt N ≤ tolerance U N := le_mul_of_one_le_right
    (Real.sqrt_nonneg _) (Real.one_le_rpow hl (hC.trans hCU))
  have h₂ : tolerance C N ≤ tolerance U N :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hl hCU) (Real.sqrt_nonneg _)
  have ht : 0 ≤ tolerance U N := (Real.sqrt_nonneg _).trans h₁
  have hpow : (Q:ℝ) ≤ (Q:ℝ)^4 := by
    rcases Q.eq_zero_or_pos with h|h
    · simp [h]
    · exact le_self_pow₀ (by exact_mod_cast h : (1:ℝ) ≤ Q) (by decide)
  have h₃ := (mul_le_mul_of_nonneg_right hc (by linarith : 0 ≤ tolerance U N + 1)).trans hp
  have h₄ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (Q:ℝ)^4 by positivity)
  have h₅ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (Q:ℝ)^4 by positivity)
  have h₆ := mul_nonneg (show 0 ≤ (Q:ℝ)^4 by positivity) ht
  rw [show 8*(N:ℝ)/(Real.log N)^4 = 4 * (2*(N:ℝ)/(Real.log N)^4) by ring]
  linarith [show 0 ≤ (Q:ℝ)^4 by positivity]

theorem main_cost {U M : ℝ} {N : ℕ} (hM : 0 ≤ M)
    (hl : 1 ≤ Real.log N) (hll : 1 ≤ Real.log (Real.log N))
    (hw : PrimeBand.weight (lower U N) (Real.sqrt N) ≤
      (2*U+12) * Real.log (Real.log N)) :
    (6*(N:ℝ)/Real.log N)*(M*Real.log (Real.log N)/(Real.log N)^2)*
      PrimeBand.weight (lower U N) (Real.sqrt N) ≤ 6*M*(2*U+12)*scale N := by
  have h₁ : 0 < Real.log N := by linarith
  have h₂ : 0 < Real.log (Real.log N) := by linarith
  refine (mul_le_mul_of_nonneg_left hw (by positivity :
    0 ≤ (6*(N:ℝ)/Real.log N)*(M*Real.log (Real.log N)/(Real.log N)^2))).trans_eq ?_
  unfold scale
  ring

theorem uniform {C M : ℝ} (hC : 0 ≤ C) (hM : 0 < M) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, ∀ (Q : ℕ) (k : Kernel Q),
      (Q:ℝ)^8 ≤ Real.sqrt N →
      k.energy ≤ M * Real.log (Real.log N) / (Real.log N)^2 →
      ∑ n ∈ range N, (k.weight n)^2 ≤ (N:ℝ)*(Real.log N)^256 →
      (Q:ℝ) ≤ lower (C+260) N ∧
      ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
        2*(Q:ℝ) + (∑ d ∈ D, k.weight d) ≤ B*scale N := by
  let U := C + 260
  have hU : 0 ≤ U := by unfold U; linarith
  refine ⟨10+6*M*(2*U+12),by positivity,?_⟩
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨K,hK,hband⟩ := PrimeBand.weight_bounds
  filter_upwards [scale_bound U,CapacityUpper.lower_wide U,
    (CapacityUpper.lower_grows U).eventually (eventually_ge_atTop K),
    hg.eventually (eventually_ge_atTop 1),
    (Real.tendsto_log_atTop.comp hg).eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 1,absorb] with N hb hwide hy hl hll hn hab
  intro Q k hQ hE hS
  change 1 ≤ Real.log N at hl
  change 1 ≤ Real.log (Real.log N) at hll
  have hN : (1:ℝ) < N := by exact_mod_cast hn
  have hl' : 0 < Real.log N := by linarith
  have hll' : 0 < Real.log (Real.log N) := by linarith
  have hh := (price hU hl hN.le).1
  have hcut := wide_cut hU hl hQ hb
  have hlow : (Q:ℝ) ≤ lower U N := by
    refine le_trans ?_ hcut
    rcases Q.eq_zero_or_pos with h|h
    · simp [h]
    · exact le_self_pow₀ (by exact_mod_cast h : (1:ℝ) ≤ Q) (by decide)
  refine ⟨hlow,?_⟩
  intro D A hs ht
  have hw := (hband _ hy _ hh).2
  rw [CapacityUpper.log_lower hN,Real.log_sqrt (Nat.cast_nonneg _)] at hw
  have hweight : PrimeBand.weight (lower U N) (Real.sqrt N) ≤
      (2*U+12) * Real.log (Real.log N) := by linarith
  have hfin := weighted_bound hs ht hN hl hlow (by linarith) hh hwide hb
    (by positivity) hE
  have htail := tail_cost hC hl hN.le hS
  have ho := overhead hC (show C ≤ U by unfold U; linarith) hl hN.le hcut
  have hmain := main_cost hM.le hl hll hweight
  have hab' : 2*(N:ℝ)/(Real.log N)^4 ≤ 2*scale N := hab.trans_eq (by unfold scale; ring)
  change Real.sqrt (lower U N * (tolerance C N + 1) * _) ≤ _ at htail
  rw [show 8*(N:ℝ)/(Real.log N)^4 = 4 * (2*(N:ℝ)/(Real.log N)^4) by ring] at ho
  linarith only [hfin,htail,ho,hmain,hab']

theorem paired_estimate (hk : Supply) {C : ℝ} (hC : 0 ≤ C) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
        ((paired N D).card:ℝ) ≤ M*scale N := by
  obtain ⟨M,hM,hkern⟩ := hk
  obtain ⟨B,hB,h⟩ := uniform hC hM
  refine ⟨B,hB,?_⟩
  filter_upwards [h,hkern] with N h₁ h₂
  intro he D A hs ht
  obtain ⟨Q,k,hQ,hmaj,hE,hS⟩ := h₂ he
  exact (paired_le hs hmaj).trans ((h₁ Q k hQ hE hS).2 D A hs ht)

theorem representation_estimate (hk : Supply) {C : ℝ} (hC : 0 ≤ C) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
        ((representations N).card:ℝ) ≤ M*scale N := by
  obtain ⟨M,hM,he⟩ := paired_estimate hk hC
  refine ⟨2*M,by positivity,?_⟩
  filter_upwards [he] with N h
  intro hn D A hs ht
  have hc : ((representations N).card:ℝ) ≤ 2*((paired N D).card:ℝ) := by
    exact_mod_cast pair_cover hs
  linarith [h hn D A hs ht]

def UnpairedClaim : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∃ M : ℝ, 0 < M ∧ ∀ᶠ N : ℕ in atTop, Even N →
    ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ((D \ paired N D).card:ℝ) ≤ M*scale N

theorem necessity (h : Published) : UnpairedClaim := by
  intro C hC
  obtain ⟨M,H,hM,_,hm⟩ := h C hC
  refine ⟨M,hM,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop H)] with N hn
  intro he D A hs ht
  have hp := hm N D A he hn hs.1 hs.2.1 hs.2.2.1
    ((PrimitiveTests.shape_pair N D A).mpr hs.2.2.2) ht
  have hh : ((D \ paired N D).card:ℝ) ≤ D.card :=
    Nat.cast_le.mpr (card_le_card sdiff_subset)
  exact hh.trans (hp.trans_eq (by unfold scale; ring))

theorem exact_unpaired (hk : Supply) : Published ↔ UnpairedClaim := by
  refine ⟨necessity,?_⟩
  intro hu C hC
  obtain ⟨M,hM,hpaid⟩ := paired_estimate hk hC
  obtain ⟨L,hL,hrest⟩ := hu C hC
  obtain ⟨n₀,h₀⟩ := eventually_atTop.mp (hpaid.and hrest)
  refine ⟨M+L,max (Real.exp 4) (n₀:ℝ),by linarith,le_max_left _ _,?_⟩
  intro N D A he hn hd ha hsize hp ht
  have hN : n₀ ≤ N := by exact_mod_cast (le_max_right _ _).trans hn
  have hs : Shape N D A :=
    ⟨hd,ha,hsize,(PrimitiveTests.shape_pair N D A).mp hp⟩
  have hsum := add_le_add ((h₀ N hN).2 he D A hs ht) ((h₀ N hN).1 he D A hs ht)
  have hsub : paired N D ⊆ D := filter_subset _ _
  rw [← Nat.cast_add,card_sdiff_add_card_eq_card hsub] at hsum
  exact hsum.trans_eq (by unfold scale; ring)

end
end PairedAsymptotic

namespace DivisorMoments
open Finset Real
open scoped Pointwise
noncomputable section

def tau (n : ℕ) : ℝ := n.divisors.card

theorem tau_pos (n : ℕ) : 0 ≤ tau n := Nat.cast_nonneg _

theorem submult (m n : ℕ) : tau (m*n) ≤ tau m * tau n := by
  unfold tau
  rw [Nat.divisors_mul]
  exact_mod_cast (Finset.card_mul_le (s:=m.divisors) (t:=n.divisors))

def harmonicMoment (k X : ℕ) := ∑ n ∈ Icc 1 X, tau n ^ k / n

theorem step (X : ℕ) (f g : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n)
    (hm : ∀ a b : ℕ, 0 < a → 0 < b → f (a*b) ≤ f a * g b) :
    ∑ n ∈ Icc 1 X, tau n * f n ≤
      ∑ a ∈ Icc 1 X, ∑ b ∈ Icc 1 (X/a), f a * g b := by
  let S := (Icc 1 X).sigma (fun n => n.divisors)
  let T := (Icc 1 X).sigma (fun a => Icc 1 (X/a))
  let F := fun t : (_ : ℕ) × ℕ => (⟨t.2,t.1/t.2⟩ : (_ : ℕ) × ℕ)
  have h (t : (_ : ℕ) × ℕ) (ht : t ∈ S) :
      F t ∈ T ∧ (F t).1 * (F t).2 = t.1 := by
    obtain ⟨hx,hd⟩ := mem_sigma.mp ht
    obtain ⟨hdv,hpos⟩ := Nat.mem_divisors.mp hd
    have h₁ := Nat.pos_of_dvd_of_pos hdv (mem_Icc.mp hx).1
    have h₂ := Nat.le_of_dvd (mem_Icc.mp hx).1 hdv
    exact ⟨mem_sigma.mpr ⟨mem_Icc.mpr ⟨h₁,h₂.trans (mem_Icc.mp hx).2⟩,
      mem_Icc.mpr ⟨Nat.div_pos h₂ h₁,Nat.div_le_div_right (mem_Icc.mp hx).2⟩⟩,
      Nat.mul_div_cancel' hdv⟩
  have hi : Set.InjOn F ↑S := by
    rintro ⟨x,a⟩ hx ⟨y,b⟩ hy he
    have h₁ : x = y := (h _ hx).2.symm.trans
      ((congrArg (fun p => p.1*p.2) he).trans (h _ hy).2)
    have h₂ : a = b := congrArg Sigma.fst he
    subst x b
    rfl
  have hsum : ∑ t ∈ S, f t.1 ≤ ∑ t ∈ T, f t.1 * g t.2 := by
    refine sum_le_sum_of_injOn F hi (image_subset_iff.mpr (fun t ht => (h t ht).1))
      ?_ (fun _ _ _ => mul_nonneg (hf _) (hg _))
    intro t ht
    obtain ⟨ha,hb⟩ := mem_sigma.mp (h t ht).1
    exact (congrArg f (h t ht).2).symm.le.trans
      (hm _ _ (mem_Icc.mp ha).1 (mem_Icc.mp hb).1)
  simpa only [S,T,sum_sigma,sum_const,nsmul_eq_mul,tau] using hsum

theorem harmonic_bound (k X : ℕ) :
    harmonicMoment k X ≤ (1+Real.log X)^(2^k:ℕ) := by
  induction k with
  | zero =>
    simpa only [harmonicMoment,pow_zero,pow_one,one_div,harmonic_eq_sum_Icc,
      Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using harmonic_le_one_add_log X
  | succ k ih =>
    let f := fun n : ℕ => tau n ^ k / n
    have hf (n : ℕ) : 0 ≤ f n := div_nonneg (pow_nonneg (tau_pos _) _) (Nat.cast_nonneg _)
    have hmul (a b : ℕ) (_ : 0 < a) (_ : 0 < b) : f (a*b) ≤ f a * f b := by
      unfold f
      rw [div_mul_div_comm,Nat.cast_mul,← mul_pow]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (tau_pos _) (submult a b) _)
        (by positivity)
    have hm := step X f f hf hf hmul
    have hs : harmonicMoment (k+1) X = ∑ n ∈ Icc 1 X, tau n * f n := by
      unfold harmonicMoment f
      simp only [pow_succ',mul_div_assoc]
    rw [hs]
    refine hm.trans ?_
    have sub (a : ℕ) : (∑ b ∈ Icc 1 (X/a), f a * f b) ≤ f a * harmonicMoment k X := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
        (Icc_subset_Icc le_rfl (Nat.div_le_self _ _)) (fun _ _ _ => hf _)) (hf a)
    refine (sum_le_sum (fun a _ => sub a)).trans ?_
    rw [← sum_mul,pow_succ,pow_mul,sq]
    have hn : 0 ≤ harmonicMoment k X := sum_nonneg (fun n _ => hf n)
    exact mul_self_le_mul_self hn ih

theorem moment_bound (k X : ℕ) (hx : 1 ≤ X) :
    ∑ n ∈ Icc 1 X, tau n ^ k ≤ (X:ℝ) * (1 + Real.log X)^((2^k:ℕ)-1) := by
  induction k generalizing X with
  | zero => simp
  | succ k ih =>
    let f := fun n => tau n ^ k
    have hf (n : ℕ) : 0 ≤ f n := pow_nonneg (tau_pos _) _
    have hm := step X f f hf hf (by
      intro a b _ _
      unfold f
      rw [← mul_pow]
      exact pow_le_pow_left₀ (tau_pos _) (submult a b) _)
    have he : ∑ n ∈ Icc 1 X, tau n ^ (k+1) = ∑ n ∈ Icc 1 X, tau n * f n := by
      simp only [pow_succ',f]
    rw [he]
    refine hm.trans ?_
    let L := 1 + Real.log X
    have hL : 0 ≤ L := add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast hx))
    let b := (2^k:ℕ)-1
    have row (a : ℕ) (ha : a ∈ Icc 1 X) :
        ∑ j ∈ Icc 1 (X/a), f a * f j ≤ (f a/a) * ((X:ℝ)*L^b) := by
      have hp : 1 ≤ X/a := Nat.div_pos (mem_Icc.mp ha).2 (mem_Icc.mp ha).1
      have hp' : (1:ℝ) ≤ (X/a:ℕ) := by exact_mod_cast hp
      have hl : 1+Real.log (X/a:ℕ) ≤ L := by
        unfold L
        exact add_le_add_right (Real.log_le_log (by linarith)
          (by exact_mod_cast Nat.div_le_self X a)) _
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left (ih (X/a) hp) (hf a)).trans ?_
      have hpow := pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg hp')) hl b
      refine (mul_le_mul_of_nonneg_left (mul_le_mul Nat.cast_div_le hpow
        (pow_nonneg (add_nonneg zero_le_one (Real.log_nonneg hp')) _) (by positivity))
        (hf a)).trans_eq ?_
      ring
    refine (sum_le_sum row).trans ?_
    rw [← sum_mul]
    have hb := mul_le_mul_of_nonneg_right (harmonic_bound k X)
      (show 0 ≤ (X:ℝ)*L^b by positivity)
    refine hb.trans_eq ?_
    change L ^ (2^k:ℕ) * (X * L^b) = X * L ^ ((2^(k+1):ℕ)-1)
    rw [show (2^(k+1):ℕ)-1 = 2^k+b by
      have h : 0 < (2:ℕ)^k := by positivity
      unfold b; rw [pow_succ]; omega,pow_add]
    ring

theorem reflected_moment (N : ℕ) (hn : 1 ≤ N) :
    ∑ a ∈ Ioo 0 N, tau (a*(N-a)) ^ 4 ≤ (N:ℝ)*(1+Real.log N)^255 := by
  have h (a : ℕ) : 2*tau (a*(N-a))^4 ≤ tau a^8 + tau (N-a)^8 := by
    have hh := pow_le_pow_left₀ (tau_pos _) (submult a (N-a)) 4
    rw [mul_pow] at hh
    nlinarith [sq_nonneg (tau a^4 - tau (N-a)^4)]
  have h₁ : ∑ a ∈ Ioo 0 N, tau a^8 ≤ ∑ a ∈ Icc 1 N, tau a^8 := by
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro a ha
    obtain ⟨hx,hy⟩ := mem_Ioo.mp ha
    exact mem_Icc.mpr ⟨hx,hy.le⟩
  have h₂ : ∑ a ∈ Ioo 0 N, tau (N-a)^8 ≤ ∑ a ∈ Icc 1 N, tau a^8 := by
    refine sum_le_sum_of_injOn (fun a => N-a) ?_ ?_ (fun _ _ => le_rfl)
      (fun _ _ _ => by positivity)
    · intro a ha b hb he
      have h₁ := (mem_Ioo.mp ha).2
      have h₂ := (mem_Ioo.mp hb).2
      change N-a = N-b at he
      omega
    · apply image_subset_iff.mpr
      intro a ha
      have h₃ := (mem_Ioo.mp ha).2
      exact mem_Icc.mpr ⟨by omega,Nat.sub_le _ _⟩
  have hb : ∑ a ∈ Icc 1 N, tau a^8 ≤ (N:ℝ)*(1+Real.log N)^255 := moment_bound 8 N hn
  have hh := sum_le_sum (s:=Ioo 0 N) (fun a _ => h a)
  rw [← mul_sum,sum_add_distrib] at hh
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  exact hh.trans ((add_le_add (h₁.trans hb) (h₂.trans hb)).trans_eq (two_mul _).symm)

end
end DivisorMoments

namespace SquareSieve
open Finset Real PeriodicSieve PairedBound DivisorMoments
noncomputable section

structure Coeff (z : ℕ) where
  pos : 1 ≤ z
  coeff : ℕ → ℝ
  unit : coeff 1 = 1
  bound : ∀ d ∈ Icc 1 z, |coeff d| ≤ 1

namespace Coeff
variable {z : ℕ} (w : Coeff z)

def atom (N d n : ℕ) : ℝ := if n*n ≡ n*N [MOD d] then w.coeff d else 0
def linear (N n : ℕ) := ∑ d ∈ Icc 1 z, w.atom N d n
def packet (N q n : ℕ) :=
  ∑ d ∈ Icc 1 z, ∑ e ∈ Icc 1 z,
    if d*e = q then w.atom N d n * w.atom N e n else 0

theorem atom_dvd {N n : ℕ} (hn : n ≤ N) (d : ℕ) :
    w.atom N d n = if d ∣ n*(N-n) then w.coeff d else 0 := by
  unfold atom
  simp only [Nat.modEq_iff_dvd' (Nat.mul_le_mul_left n hn),Nat.mul_sub]

theorem atom_period (N d : ℕ) : PeriodicAt d (w.atom N d) := by
  intro n m h
  have he : n*n ≡ n*N [MOD d] ↔ m*m ≡ m*N [MOD d] :=
    ⟨fun h' => (h.mul h).symm.trans (h'.trans (h.mul_right N)),
     fun h' => (h.mul h).trans (h'.trans (h.mul_right N).symm)⟩
  simp only [atom,he]

theorem atom_bound (N n : ℕ) {d : ℕ} (hd : d ∈ Icc 1 z) :
    |w.atom N d n| ≤ 1 := by
  unfold atom
  split
  · exact w.bound d hd
  · norm_num

theorem packet_period (N q : ℕ) : PeriodicAt q (w.packet N q) := by
  intro n m h
  unfold packet
  refine sum_congr rfl (fun d _ => sum_congr rfl (fun e _ => ?_))
  split
  next he =>
    subst q
    rw [w.atom_period N d n m (h.of_dvd (dvd_mul_right _ _)),
        w.atom_period N e n m (h.of_dvd (dvd_mul_left _ _))]
  · rfl

theorem packet_bound (N q n : ℕ) : |w.packet N q n| ≤ ((z^2:ℕ):ℝ)^2 := by
  have h (d : ℕ) (hd : d ∈ Icc 1 z) :
      |∑ e ∈ Icc 1 z, (if d*e = q then w.atom N d n * w.atom N e n else 0)| ≤ (z:ℝ) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hh := sum_le_card_nsmul (Icc 1 z)
      (fun e => |if d*e = q then w.atom N d n * w.atom N e n else 0|) 1 (by
        intro e he
        split
        · rw [abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) (w.atom_bound N n he)).trans
            (w.atom_bound N n hd)
        · norm_num)
    simpa using hh
  unfold packet
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans ?_)
  have h₁ : 1 ≤ (z:ℝ) := by exact_mod_cast w.pos
  simp only [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_pow,← sq]
  exact le_self_pow₀ (one_le_pow₀ h₁) (by decide)

theorem square (N n : ℕ) :
    ∑ q ∈ Icc 1 (z^2), w.packet N q n = (w.linear N n)^2 := by
  unfold packet linear
  rw [sum_comm,sq (∑ d ∈ Icc 1 z, w.atom N d n),sum_mul]
  refine sum_congr rfl (fun d hd => ?_)
  rw [sum_comm,mul_sum]
  refine sum_congr rfl (fun e he => ?_)
  have hm : d*e ∈ Icc 1 (z^2) := by
    obtain ⟨hd₁,hd₂⟩ := mem_Icc.mp hd
    obtain ⟨he₁,he₂⟩ := mem_Icc.mp he
    exact mem_Icc.mpr ⟨Nat.mul_pos hd₁ he₁,by rw [sq]; exact Nat.mul_le_mul hd₂ he₂⟩
  simp [hm]

def kernel (N : ℕ) : Kernel (z^2) where
  term := w.packet N
  periodic q _ := w.packet_period N q
  bound q _ n := w.packet_bound N q n
  positive n := (sq_nonneg _).trans_eq (w.square N n).symm

theorem value (N n : ℕ) : (w.kernel N).weight n = (w.linear N n)^2 := w.square N n

theorem majorizes (N : ℕ) : Majorizes N (w.kernel N) := by
  intro n hp hn hq hl hr
  have hz : z ≤ z^2 := le_self_pow₀ w.pos (by decide)
  have zero (d : ℕ) (hd : d ∈ Icc 1 z) (hne : d ≠ 1) : ¬ d ∣ n*(N-n) := by
    intro h
    obtain ⟨a,b,ha,hb,rfl⟩ := Nat.dvd_mul.mp h
    have hd' := (mem_Icc.mp hd).2.trans hz
    have h₁ : a = 1 := (hp.eq_one_or_self_of_dvd a ha).resolve_right (fun e => by
      have ha' := Nat.le_of_dvd (mem_Icc.mp hd).1 (dvd_mul_right a b)
      omega)
    have h₂ : b = 1 := (hq.eq_one_or_self_of_dvd b hb).resolve_right (fun e => by
      have hb' := Nat.le_of_dvd (mem_Icc.mp hd).1 (dvd_mul_left b a)
      omega)
    exact hne (by rw [h₁,h₂,mul_one])
  rw [w.value,linear,sum_eq_single_of_mem 1 (mem_Icc.mpr ⟨le_rfl,w.pos⟩)]
  · simp [w.atom_dvd hn.le,w.unit]
  · intro d hd hne
    simp [w.atom_dvd hn.le,zero d hd hne]

theorem trivial (N n : ℕ) : |w.linear N n| ≤ (z:ℝ) := by
  unfold linear
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using sum_le_sum (s:=Icc 1 z) (fun d hd => w.atom_bound N n hd)

theorem divisor_bound {N n : ℕ} (hn : n ∈ Ioo 0 N) :
    |w.linear N n| ≤ tau (n*(N-n)) := by
  obtain ⟨hx,hy⟩ := mem_Ioo.mp hn
  have hn' : n*(N-n) ≠ 0 := (Nat.mul_pos hx (Nat.sub_pos_of_lt hy)).ne'
  have h (d : ℕ) (hd : d ∈ Icc 1 z) :
      |w.atom N d n| ≤ if d ∣ n*(N-n) then (1:ℝ) else 0 := by
    rw [w.atom_dvd hy.le]
    split
    · exact w.bound d hd
    · simp
  unfold linear
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans ?_)
  rw [sum_boole]
  exact Nat.cast_le.mpr (card_le_card (fun _ hd =>
    Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,hn'⟩))

theorem moment_raw {N : ℕ} (hn : 1 ≤ N) :
    ∑ n ∈ range N, ((w.kernel N).weight n)^2 ≤
      (z:ℝ)^4 + (N:ℝ)*(1+Real.log N)^255 := by
  have he : range N = insert 0 (Ioo 0 N) := by
    ext n
    simp only [mem_range,mem_insert,mem_Ioo]
    omega
  rw [he,sum_insert (by simp)]
  have heq (n : ℕ) : ((w.kernel N).weight n)^2 = |w.linear N n|^4 := by
    rw [w.value,pow_abs,show (4:ℕ) = 2*2 by decide,pow_mul,abs_of_nonneg (sq_nonneg _)]
  simp_rw [heq]
  refine add_le_add (pow_le_pow_left₀ (abs_nonneg _) (w.trivial _ _) _) ?_
  exact (sum_le_sum (fun n h => pow_le_pow_left₀ (abs_nonneg _)
    (w.divisor_bound h) 4)).trans (reflected_moment N hn)

theorem moment {N : ℕ} (hn : 1 ≤ N) (hz : ((z^2:ℕ):ℝ)^8 ≤ Real.sqrt N)
    (hL : (2:ℝ)^256 ≤ Real.log N) :
    ∑ n ∈ range N, ((w.kernel N).weight n)^2 ≤ (N:ℝ)*(Real.log N)^256 := by
  have hL' : 1 ≤ Real.log N := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans hL
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hz' : (1:ℝ) ≤ z := by exact_mod_cast w.pos
  have hsmall : (z:ℝ)^4 ≤ (N:ℝ) := by
    rw [Nat.cast_pow,← pow_mul] at hz
    exact (pow_le_pow_right₀ hz' (by decide : 4 ≤ 2*8)).trans (hz.trans
      (Real.sqrt_le_iff.mpr ⟨by positivity,le_self_pow₀ hn' (by decide)⟩))
  have h₁ : (1:ℝ) ≤ (1+Real.log N)^255 := one_le_pow₀ (by linarith only [hL'])
  have h₂ := pow_le_pow_left₀ (by linarith only [hL'] : 0 ≤ 1+Real.log N)
    (by linarith only [hL'] : 1+Real.log N ≤ 2*Real.log N) 255
  have h₃ : 2*(1+Real.log N)^255 ≤ (Real.log N)^256 := by
    refine (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [mul_pow,← mul_assoc,← pow_succ',pow_succ' (Real.log N) 255]
    exact mul_le_mul_of_nonneg_right hL (pow_nonneg (zero_le_one.trans hL') _)
  refine (w.moment_raw hn).trans ?_
  have h₄ := hsmall.trans (le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) N) h₁)
  refine (add_le_add h₄ le_rfl).trans ?_
  rw [← mul_add,← two_mul]
  exact mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg _)

end Coeff
end
end SquareSieve

namespace FiniteEnergy
open Finset Real PeriodicSieve SquareSieve PairedBound PairedAsymptotic
open Filter
noncomputable section

def joint (N d e : ℕ) : ℝ :=
  (∑ r ∈ range (d*e),
    if r*r ≡ r*N [MOD d] ∧ r*r ≡ r*N [MOD e] then (1:ℝ) else 0) / (d*e:ℕ)

def form {z : ℕ} (N : ℕ) (w : Coeff z) : ℝ :=
  ∑ d ∈ Icc 1 z, ∑ e ∈ Icc 1 z, w.coeff d * w.coeff e * joint N d e

theorem energy_formula {z : ℕ} (N : ℕ) (w : Coeff z) :
    (w.kernel N).energy = form N w := by
  let u := fun q d e r : ℕ =>
    if d*e = q then w.atom N d r * w.atom N e r else 0
  have he (q : ℕ) : mean q (w.packet N q) =
      ∑ d ∈ Icc 1 z, ∑ e ∈ Icc 1 z, (∑ r ∈ range q, u q d e r) / q := by
    unfold mean Coeff.packet
    rw [sum_comm,Finset.sum_div]
    refine sum_congr rfl (fun d _ => ?_)
    rw [sum_comm,Finset.sum_div]
  have h (d e : ℕ) (hd : d ∈ Icc 1 z) (he' : e ∈ Icc 1 z) :
      (∑ q ∈ Icc 1 (z^2), (∑ r ∈ range q, u q d e r) / q) =
        w.coeff d * w.coeff e * joint N d e := by
    have hm : d*e ∈ Icc 1 (z^2) := by
      obtain ⟨hd₁,hd₂⟩ := mem_Icc.mp hd
      obtain ⟨he₁,he₂⟩ := mem_Icc.mp he'
      exact mem_Icc.mpr ⟨Nat.mul_pos hd₁ he₁,by rw [sq]; exact Nat.mul_le_mul hd₂ he₂⟩
    rw [sum_eq_single_of_mem (d*e) hm]
    · rw [joint,← mul_div_assoc,mul_sum]
      refine congrArg (fun x : ℝ => x / (d*e:ℕ)) (sum_congr rfl ?_)
      intro r _
      unfold u Coeff.atom
      split_ifs <;> simp_all only [mul_one,mul_zero,zero_mul,and_self,not_true_eq_false]
    · intro q _ hq
      simp [u,Ne.symm hq]
  change ∑ q ∈ Icc 1 (z^2), mean q (w.packet N q) = _
  simp_rw [he]
  rw [sum_comm,form]
  refine sum_congr rfl (fun d hd => ?_)
  rw [sum_comm]
  exact sum_congr rfl (fun e he' => h d e hd he')

/-- A diagonal certificate is checked only on pairs with nonzero coefficients. -/
structure Diagonal {z : ℕ} (N : ℕ) (w : Coeff z) where
  g : ℕ → ℝ
  h : ℕ → ℝ
  nonneg : ∀ l ∈ Icc 1 z, 0 ≤ h l
  positive : 0 < ∑ l ∈ Icc 1 z, h l
  local_count : ∀ d ∈ Icc 1 z, ∀ e ∈ Icc 1 z, w.coeff d ≠ 0 → w.coeff e ≠ 0 →
    joint N d e = g d * g e *
      ∑ l ∈ Icc 1 z, if l ∣ d ∧ l ∣ e then (h l)⁻¹ else 0
  transform : ∀ l ∈ Icc 1 z,
    (∑ d ∈ Icc 1 z, if l ∣ d then w.coeff d * g d else 0)^2 ≤
    (h l / (∑ i ∈ Icc 1 z, h i))^2

namespace Diagonal
variable {N z : ℕ} {w : Coeff z} (b : Diagonal N w)

def mass := ∑ l ∈ Icc 1 z, b.h l
def row (l d : ℕ) := if l ∣ d then w.coeff d * b.g d else 0

theorem diagonalize :
    form N w = ∑ l ∈ Icc 1 z, (b.h l)⁻¹ * (∑ d ∈ Icc 1 z, b.row l d)^2 := by
  let S := Icc 1 z
  let F := fun d e l => (b.h l)⁻¹ * b.row l d * b.row l e
  have entry (d : ℕ) (hd : d ∈ S) (e : ℕ) (he : e ∈ S) :
      w.coeff d * w.coeff e * joint N d e = ∑ l ∈ S, F d e l := by
    by_cases hd' : w.coeff d = 0
    · simp [hd',F,row]
    by_cases he' : w.coeff e = 0
    · simp [he',F,row]
    rw [b.local_count d hd e he hd' he',← mul_assoc,mul_sum]
    refine sum_congr rfl (fun l _ => ?_)
    unfold F row
    by_cases h₁ : l ∣ d <;> by_cases h₂ : l ∣ e <;> simp [h₁,h₂]
    ring
  calc
    _ = ∑ d ∈ S, ∑ e ∈ S, ∑ l ∈ S, F d e l :=
        sum_congr rfl (fun d hd => sum_congr rfl (entry d hd))
    _ = ∑ l ∈ S, ∑ d ∈ S, ∑ e ∈ S, F d e l := by
      rw [eq_comm,sum_comm]
      exact sum_congr rfl (fun _ _ => sum_comm)
    _ = _ := by
      refine sum_congr rfl (fun l _ => ?_)
      rw [sq,← mul_assoc,mul_sum (Icc 1 z) _ ((b.h l)⁻¹),sum_mul]
      exact sum_congr rfl (fun _ _ => (mul_sum _ _ _).symm)

theorem bound : (w.kernel N).energy ≤ 1 / b.mass := by
  have hp : 0 < b.mass := b.positive
  rw [energy_formula,b.diagonalize]
  have h (l : ℕ) (hl : l ∈ Icc 1 z) :
      (b.h l)⁻¹ * (∑ d ∈ Icc 1 z, b.row l d)^2 ≤ b.h l / b.mass^2 := by
    have h₀ := b.nonneg l hl
    refine (mul_le_mul_of_nonneg_left (b.transform l hl) (inv_nonneg.mpr h₀)).trans ?_
    change (b.h l)⁻¹ * (b.h l / b.mass)^2 ≤ _
    rcases h₀.eq_or_lt with h|h
    · simp [← h]
    · field_simp
      exact le_rfl
  refine (sum_le_sum h).trans_eq ?_
  rw [← Finset.sum_div]
  change b.mass / b.mass^2 = 1 / b.mass
  field_simp

end Diagonal

/-- Proved in ExplicitCertificates.certificates. -/
def Certificates : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ᶠ N : ℕ in atTop, Even N →
    ∃ (z : ℕ) (w : Coeff z) (b : Diagonal N w), ((z^2:ℕ):ℝ)^8 ≤ Real.sqrt N ∧
      1 / b.mass ≤ M * Real.log (Real.log N) / (Real.log N)^2

theorem supply (hc : Certificates) : Supply := by
  obtain ⟨M,hM,h⟩ := hc
  refine ⟨M,hM,?_⟩
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h,eventually_ge_atTop 1,hg.eventually (eventually_ge_atTop ((2:ℝ)^256))]
    with N hN hn hl
  intro he
  obtain ⟨z,w,b,hz,hm⟩ := hN he
  exact ⟨z^2,w.kernel N,hz,w.majorizes N,b.bound.trans hm,w.moment hn hz hl⟩

theorem reduction (hc : Certificates) : SemiprimeReduction.Published ↔ UnpairedClaim :=
  exact_unpaired (supply hc)

end
end FiniteEnergy

namespace PaddingWitness
open Finset Real ResidueSwap SwapAveraging CharacterTransfer PairedBound
noncomputable section

def removed : Finset ℕ := {3,5,19,31,61}
def inserted : Finset ℕ := {9,33,35,51,63}

theorem valid : Shape 128 removed inserted := by
  unfold Shape original removed inserted
  decide +kernel

theorem trivial_bound {q : ℕ} (χ : DirichletCharacter ℂ q) (S : Finset ℕ) :
    ‖test χ S‖ ≤ (S.card:ℝ) := by
  unfold test
  refine (norm_sum_le _ _).trans ?_
  simpa using sum_le_sum (s:=S) (fun n _ => χ.norm_le_one (n : ZMod q))

theorem every : Tests 0 128 removed inserted := by
  intro q _ χ _
  have ha : inserted.card = 5 := by decide
  have hd : removed.card = 5 := by decide
  refine (norm_sub_le_of_le (trivial_bound χ inserted) (trivial_bound χ removed)).trans ?_
  rw [ha,hd,SemiprimeReduction.tolerance,Real.rpow_zero,mul_one]
  apply Real.le_sqrt_of_sq_le
  norm_num

theorem padding : Even 128 ∧ Shape 128 removed inserted ∧ Tests 0 128 removed inserted ∧
    paired 128 removed = {19,31,61} ∧ removed \ paired 128 removed = {3,5} ∧
    representations 128 = {19,31,61,67,97,109} := by
  refine ⟨by decide,valid,every,?_⟩
  unfold representations paired original removed
  decide +kernel

end
end PaddingWitness

namespace Restorable
open Finset Filter Real SemiprimeReduction SwapAveraging CharacterTransfer
  SquareSieve PairedBound PairedAsymptotic
noncomputable section

def active (N : ℕ) (D A : Finset ℕ) :=
  D.filter (fun d => (N-d).Prime ∨ N-d ∈ A)

def free (N : ℕ) (D A : Finset ℕ) := D \ active N D A

theorem free_iff {N d : ℕ} {D A : Finset ℕ} :
    d ∈ free N D A ↔ d ∈ D ∧ ¬(N-d).Prime ∧ N-d ∉ A := by
  rw [free,Finset.mem_sdiff,active,Finset.mem_filter]
  tauto

theorem restore {N : ℕ} {D A : Finset ℕ} (hs : Shape N D A) :
    let S := ((original N \ D) ∪ A) ∪ free N D A
    ∀ x ∈ S, ∀ y ∈ S, x+y ≠ N := by
  let S := ((original N \ D) ∪ A) ∪ free N D A
  have hS (y : ℕ) (hy : y ∈ S) : y.Prime ∨ y ∈ A := by
    rcases mem_union.mp hy with h|h
    · rcases mem_union.mp h with h|h
      · exact Or.inl (mem_filter.mp (mem_sdiff.mp h).1).2
      · exact Or.inr h
    · exact Or.inl (hs.1 y (free_iff.mp h).1).1
  have hit (x y : ℕ) (hx : x ∈ free N D A) (hy : y ∈ S) (he : x+y=N) : False := by
    obtain ⟨_,h₁,h₂⟩ := free_iff.mp hx
    rw [show N-x=y by omega] at h₁ h₂
    exact (hS y hy).elim h₁ h₂
  change ∀ x ∈ S, ∀ y ∈ S, x+y ≠ N
  intro x hx y hy he
  rcases mem_union.mp hx with h|h
  · rcases mem_union.mp hy with h'|h'
    · exact hs.2.2.2 x h y h' he
    · exact hit y x h' hx (by omega)
  · exact hit x y h hy he

theorem prime_part {p m : ℕ} (hp : p.Prime) (hm : m ∣ p) (hl : m < p) : m = 1 :=
  (hp.eq_one_or_self_of_dvd m hm).resolve_right (ne_of_lt hl)

theorem core_majorant {N d z : ℕ} {A : Finset ℕ} {U : ℝ}
    (w : Coeff z) (hp : d.Prime) (hn : d < N) (hd : z^2 < d)
    (ha : N-d ∈ core U N A) (hz : ((z^2:ℕ):ℝ) ≤ lower U N) :
    1 ≤ (w.kernel N).weight d := by
  obtain ⟨_,p,r,hp',hr,hle,he,hlo,_⟩ := mem_core.mp ha
  have hzp : z^2 < p := by exact_mod_cast hz.trans_lt hlo
  have hz' : z ≤ z^2 := le_self_pow₀ w.pos (by decide)
  have hnone (a : ℕ) (ha : a ∈ Icc 1 z) (hne : a ≠ 1) : ¬ a ∣ d*(N-d) := by
    intro h
    rw [← he] at h
    obtain ⟨m,b,hm,hb,rfl⟩ := Nat.dvd_mul.mp h
    have ha₁ := (mem_Icc.mp ha).1
    have ha₂ := (mem_Icc.mp ha).2.trans hz'
    have h₁ := prime_part hp hm ((Nat.le_of_dvd ha₁
        (dvd_mul_right m b)).trans_lt (ha₂.trans_lt hd))
    subst m
    rw [one_mul] at ha₁ ha₂ hne
    obtain ⟨s,t,hs,ht,rfl⟩ := Nat.dvd_mul.mp hb
    have h₂ := prime_part hp' hs ((Nat.le_of_dvd ha₁
      (dvd_mul_right s t)).trans_lt (ha₂.trans_lt hzp))
    have h₃ := prime_part hr ht ((Nat.le_of_dvd ha₁
      (dvd_mul_left t s)).trans_lt (ha₂.trans_lt (hzp.trans_le hle)))
    exact hne (by rw [h₂,h₃,mul_one])
  rw [w.value,Coeff.linear,sum_eq_single_of_mem 1 (mem_Icc.mpr ⟨le_rfl,w.pos⟩)]
  · simp [w.atom_dvd hn.le,w.unit]
  · intro a ha hne
    simp [w.atom_dvd hn.le,hnone a ha hne]

theorem charge {N z : ℕ} {U : ℝ} {D A : Finset ℕ}
    (hs : Shape N D A) (w : Coeff z) (hz : ((z^2:ℕ):ℝ) ≤ lower U N) :
    ((active N D A).card:ℝ) ≤ ((A \ core U N A).card:ℝ) +
      (2*((z^2:ℕ):ℝ) + ∑ d ∈ D, (w.kernel N).weight d) := by
  let Q := z^2
  let V := A \ core U N A
  let G := D.filter (fun d => 1 ≤ (w.kernel N).weight d)
  let L := Icc 1 Q
  have hsub : active N D A ⊆ V.image (fun a => N-a) ∪
      ((L ∪ L.image (fun a => N-a)) ∪ G) := by
    intro d h
    obtain ⟨hm,hor⟩ := mem_filter.mp h
    obtain ⟨hp,hn⟩ := hs.1 d hm
    by_cases hd : d ≤ Q
    · exact mem_union_right _ (mem_union_left _ (mem_union_left _
        (mem_Icc.mpr ⟨hp.pos,hd⟩)))
    by_cases he : N-d ≤ Q
    · exact mem_union_right _ (mem_union_left _ (mem_union_right _
        (mem_image.mpr ⟨N-d,mem_Icc.mpr ⟨by omega,he⟩,by omega⟩)))
    rcases hor with hpr|ha
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr
        ⟨hm,w.majorizes N d hp hn hpr (not_le.mp hd) (not_le.mp he)⟩))
    by_cases hc : N-d ∈ core U N A
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr
        ⟨hm,core_majorant w hp hn (not_le.mp hd) hc hz⟩))
    · exact mem_union_left _ (mem_image.mpr ⟨N-d,mem_sdiff.mpr ⟨ha,hc⟩,by omega⟩)
  have hsize : (active N D A).card ≤ V.card + (2*Q+G.card) := by
    refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add
      card_image_le ((card_union_le _ _).trans (Nat.add_le_add_right ?_ _))))
    refine (card_union_le _ _).trans ((Nat.add_le_add_left card_image_le _).trans ?_)
    simp [L,two_mul]
  have hsum : (G.card:ℝ) ≤ ∑ d ∈ D, (w.kernel N).weight d := by
    have hh : ∑ _d ∈ G, (1:ℝ) ≤ ∑ d ∈ G, (w.kernel N).weight d :=
      sum_le_sum (fun _ h => (mem_filter.mp h).2)
    simpa using hh.trans (sum_le_sum_of_subset_of_nonneg
      (show G ⊆ D from filter_subset _ _) (fun n _ _ => (w.kernel N).positive n))
  exact le_trans (by exact_mod_cast hsize : ((active N D A).card:ℝ) ≤
    (V.card:ℝ) + (2*(Q:ℝ)+G.card)) (add_le_add le_rfl (add_le_add le_rfl hsum))

theorem active_estimate (hc : FiniteEnergy.Certificates) {C : ℝ} (hC : 0 ≤ C) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
        ((active N D A).card:ℝ) ≤ L * scale N := by
  obtain ⟨M,hM,hkern⟩ := hc
  obtain ⟨B,hB,hun⟩ := uniform hC hM
  let U := C + 260
  have hU : 0 ≤ U := by unfold U; linarith
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨2+B,by linarith,?_⟩
  filter_upwards [hkern,hun,scale_bound U,absorb,
    hg.eventually (eventually_ge_atTop ((2:ℝ)^256)),eventually_ge_atTop 1]
    with N hk hu hb hab hl hn
  intro h D A hs ht
  change (2:ℝ)^256 ≤ Real.log N at hl
  have hlog := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans hl
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hn
  obtain ⟨z,w,b,hz,hdiag⟩ := hk h
  obtain ⟨hy,hw⟩ := hu _ (w.kernel N) hz (b.bound.trans hdiag) (w.moment hn hz hl)
  obtain ⟨h₁,h₂⟩ := price hU hlog hN
  have he := WeightedCore.outside hs ht h₁ hlog hb
  have hpp : 0 < Real.log N := lt_of_lt_of_le zero_lt_one hlog
  have hlow : 0 ≤ lower U N := by unfold lower smoothScale; positivity
  have ht' : tolerance C N ≤ tolerance U N := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hlog (by unfold U; linarith)) (Real.sqrt_nonneg _)
  have hout : ((A \ core U N A).card:ℝ) ≤ 2*scale N :=
    he.trans ((mul_le_mul_of_nonneg_left (add_le_add ht' le_rfl) hlow).trans
      (h₂.trans (hab.trans_eq (by unfold scale; ring))))
  refine (charge hs w hy).trans ?_
  rw [add_mul]
  exact add_le_add hout (hw D A hs ht)

/-- For a deletion set with no freely restorable element the target follows. -/
theorem no_free_estimate (hc : FiniteEnergy.Certificates) {C : ℝ} (hC : 0 ≤ C) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∀ D A : Finset ℕ, Shape N D A → Tests C N D A → free N D A = ∅ →
        (D.card:ℝ) ≤ L * scale N := by
  obtain ⟨M,hM,h⟩ := active_estimate hc hC
  refine ⟨M,hM,?_⟩
  filter_upwards [h] with N hN
  intro hn D A hs ht he
  have hsub : D ⊆ active N D A := sdiff_eq_empty_iff_subset.mp he
  exact (Nat.cast_le.mpr (card_le_card hsub)).trans (hN hn D A hs ht)

def FreeClaim : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∃ M : ℝ, 0 < M ∧ ∀ᶠ N : ℕ in atTop, Even N →
    ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ((free N D A).card:ℝ) ≤ M*scale N

theorem necessary (h : Published) : FreeClaim := by
  intro C hC
  obtain ⟨M,hM,hmain⟩ := necessity h C hC
  refine ⟨M,hM,?_⟩
  filter_upwards [hmain] with N hn
  intro he D A hs ht
  have hsub : free N D A ⊆ D \ paired N D := by
    intro d hd
    obtain ⟨hm,hp,_⟩ := free_iff.mp hd
    exact mem_sdiff.mpr ⟨hm,fun h => hp (mem_filter.mp h).2⟩
  exact (Nat.cast_le.mpr (card_le_card hsub)).trans (hn he D A hs ht)

/-- With the arithmetic certificate input, only freely restorable deletions
remain to be bounded. All hypotheses are tested on the original sets. -/
theorem exact_free (hc : FiniteEnergy.Certificates) : Published ↔ FreeClaim := by
  refine ⟨necessary,?_⟩
  intro hu C hC
  obtain ⟨M,hM,hactive⟩ := active_estimate hc hC
  obtain ⟨L,hL,hrest⟩ := hu C hC
  obtain ⟨n₀,h₀⟩ := eventually_atTop.mp (hactive.and hrest)
  refine ⟨M+L,max (Real.exp 4) (n₀:ℝ),by linarith,le_max_left _ _,?_⟩
  intro N D A he hn hd ha hsize hp ht
  have hN : n₀ ≤ N := by exact_mod_cast (le_max_right _ _).trans hn
  have hs : Shape N D A :=
    ⟨hd,ha,hsize,(PrimitiveTests.shape_pair N D A).mp hp⟩
  have hsum := add_le_add ((h₀ N hN).2 he D A hs ht) ((h₀ N hN).1 he D A hs ht)
  have hsub : active N D A ⊆ D := filter_subset _ _
  rw [free,← Nat.cast_add,card_sdiff_add_card_eq_card hsub] at hsum
  exact hsum.trans_eq (by unfold scale; ring)

theorem witness : Shape 128 PaddingWitness.removed PaddingWitness.inserted ∧
    Tests 0 128 PaddingWitness.removed PaddingWitness.inserted ∧
    free 128 PaddingWitness.removed PaddingWitness.inserted = {3,5} := by
  exact ⟨PaddingWitness.valid,PaddingWitness.every,by decide⟩

end
end Restorable

namespace PairFrequency
open Finset Filter Real CharacterTransfer SwapAveraging PairedAsymptotic PairedBound
open scoped Classical Topology
noncomputable section

def admissible (C : ℝ) (N : ℕ) : Prop :=
  Even N ∧ ∃ D A : Finset ℕ, Shape N D A ∧ Tests C N D A

def hits (C : ℝ) (X : ℕ) :=
  (X.primesLE ×ˢ X.primesLE).filter (fun t => admissible C (t.1+t.2))

def count (C : ℝ) (N : ℕ) := if admissible C N then (representations N).card else 0

theorem double (C : ℝ) (X : ℕ) :
    (hits C X).card ≤ ∑ N ∈ Icc 1 (2*X), count C N := by
  let F := fun N => if admissible C N then representations N else (∅ : Finset ℕ)
  have he : ∀ N, count C N = (F N).card := by
    intro N
    unfold count F
    split <;> simp
  simp_rw [he]
  rw [← card_sigma]
  apply card_le_card_of_injOn (fun t : ℕ × ℕ => (⟨t.1+t.2,t.1⟩ : (_ : ℕ) × ℕ))
  · rintro ⟨p,q⟩ ht
    obtain ⟨hm,ha⟩ := mem_filter.mp ht
    obtain ⟨hp,hq⟩ := mem_product.mp hm
    obtain ⟨hp₁,hp₂⟩ := Nat.mem_primesLE.mp hp
    obtain ⟨hq₁,hq₂⟩ := Nat.mem_primesLE.mp hq
    have hp' : 1 < p := hp₂.one_lt
    have hq' : 1 < q := hq₂.one_lt
    change admissible C (p+q) at ha
    change (⟨p+q,p⟩ : (_ : ℕ) × ℕ) ∈ _
    refine mem_sigma.mpr ⟨mem_Icc.mpr ⟨by dsimp; omega,by dsimp; omega⟩,?_⟩
    change p ∈ F (p+q)
    rw [show F (p+q) = representations (p+q) by simp [F,ha]]
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioo.mpr ⟨hp',by omega⟩,hp₂⟩,
      by simpa using hq₂⟩
  · rintro ⟨p,q⟩ _ ⟨r,s⟩ _ h
    have h₁ : p+q = r+s := congrArg Sigma.fst h
    have h₂ : p = r := congrArg (fun t : (_ : ℕ) × ℕ => t.2) h
    simp only [Prod.mk.injEq]
    exact ⟨h₂,by omega⟩

theorem trivial (C : ℝ) (N : ℕ) : count C N ≤ N := by
  have hs : representations N ⊆ Icc 1 N := by
    intro n h
    have h' := mem_Ioo.mp (mem_filter.mp (mem_filter.mp h).1).1
    exact mem_Icc.mpr ⟨h'.1.le,h'.2.le⟩
  unfold count
  split
  · simpa using card_le_card hs
  · exact Nat.zero_le _

theorem large_n (hc : FiniteEnergy.Certificates) {C δ : ℝ} (hC : 0 ≤ C) (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, (count C N:ℝ) ≤ δ * N / (Real.log N)^2 := by
  obtain ⟨M,hM,hm⟩ := representation_estimate (FiniteEnergy.supply hc) hC
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht : Tendsto (fun N : ℕ => (Real.log (Real.log N))^2 / Real.log N)
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero.comp hg
  filter_upwards [hm,ht.eventually (gt_mem_nhds (div_pos hd hM)),eventually_gt_atTop 1]
      with N h hδ hn
  have hp := Real.log_pos (show (1:ℝ) < N by exact_mod_cast hn)
  unfold count
  split
  next he =>
    obtain ⟨he,D,A,hs,htest⟩ := he
    refine (h he D A hs htest).trans ?_
    unfold scale
    have hh := (lt_div_iff₀ hM).mp hδ
    field_simp at hh ⊢
    nlinarith [mul_le_mul_of_nonneg_right hh.le (Nat.cast_nonneg (α:=ℝ) N)]
  · simp only [Nat.cast_zero]
    positivity

theorem uniform_count (hc : FiniteEnergy.Certificates) {C δ : ℝ}
    (hC : 0 ≤ C) (hd : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ∀ N ≤ 2*X, (count C N:ℝ) ≤ δ * X / (Real.log X)^2 := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp (large_n hc hC (by positivity : 0 < δ/8))
  have ht : Tendsto (fun X : ℕ => (Real.log X)^2 / Real.sqrt X) atTop (𝓝 0) := by
    simpa [Function.comp_def,Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually (gt_mem_nhds hd),eventually_gt_atTop 1,
    eventually_ge_atTop (K^2)] with X h hx hKX
  intro N hn
  have hx' : (1:ℝ) < X := by exact_mod_cast hx
  have hpos : (0:ℝ) < X := by linarith
  have hl := Real.log_pos hx'
  by_cases hN : (N:ℝ) ≤ Real.sqrt X
  · refine (Nat.cast_le.mpr (trivial C N)).trans (hN.trans ?_)
    rw [le_div_iff₀ (by positivity)]
    have hh := mul_le_mul_of_nonneg_left
      ((div_lt_iff₀ (Real.sqrt_pos.mpr hpos)).mp h).le (Real.sqrt_nonneg (X:ℝ))
    exact hh.trans_eq (by rw [mul_left_comm,Real.mul_self_sqrt hpos.le])
  · have hlarge := not_le.mp hN
    have hnK : (K:ℝ) ≤ Real.sqrt X := Real.le_sqrt_of_sq_le (by exact_mod_cast hKX)
    refine (hK N (by exact_mod_cast hnK.trans hlarge.le)).trans ?_
    have hh := Real.log_le_log (Real.sqrt_pos.mpr hpos) hlarge.le
    rw [Real.log_sqrt hpos.le] at hh
    have hlN : 0 < Real.log N := by linarith
    have hn' : (N:ℝ) ≤ 2*X := by exact_mod_cast hn
    calc
      _ ≤ (δ/8)*(2*X)/(Real.log X/2)^2 := by gcongr
      _ = _ := by ring

theorem rare (hc : FiniteEnergy.Certificates) {C : ℝ} (hC : 0 ≤ C) :
    Tendsto (fun X : ℕ => ((hits C X).card:ℝ) / (X.primeCounting:ℝ)^2)
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually PrimeBand.pi_bounds
  filter_upwards [uniform_count hc hC (by positivity : 0 < ε/16),hp,eventually_gt_atTop 1]
      with X h hπ hx
  have hx' : (1:ℝ) < X := by exact_mod_cast hx
  have hpos : (0:ℝ) < X := by linarith
  have hl := Real.log_pos hx'
  have hpi : (X:ℝ)/(2*Real.log X) ≤ X.primeCounting := by
    simpa only [PrimeBand.primes,Nat.floor_natCast,Nat.primesLE_card_eq_primeCounting] using hπ.1
  have hb : ((hits C X).card:ℝ) ≤ 2*X*((ε/16)*X/(Real.log X)^2) := by
    refine (Nat.cast_le.mpr (double C X)).trans ?_
    rw [Nat.cast_sum]
    refine (sum_le_sum (fun n hn => h n (mem_Icc.mp hn).2)).trans_eq ?_
    simp [nsmul_eq_mul]
  have hπpos := lt_of_lt_of_le (by positivity : (0:ℝ) < X/(2*Real.log X)) hpi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),div_lt_iff₀ (by positivity)]
  calc
    _ ≤ _ := hb
    _ = (ε/2)*(X/(2*Real.log X))^2 := by ring
    _ ≤ (ε/2)*(X.primeCounting:ℝ)^2 := by gcongr
    _ < _ := mul_lt_mul_of_pos_right (half_lt_self hε) (by positivity)

end
end PairFrequency

namespace PrimeFamilies
open Finset
noncomputable section

def good (s : Finset ℕ) := ∀ p ∈ s, Nat.Prime p
def value (s : Finset ℕ) := ∏ p ∈ s, p
def family (z : ℕ) := z.primesLE.powerset.filter (fun s => value s ≤ z)

theorem good.sub {s t : Finset ℕ} (hs : good s) (h : t ⊆ s) : good t :=
  fun _ hp => hs _ (h hp)

theorem good.union {s t : Finset ℕ} (hs : good s) (ht : good t) : good (s ∪ t) := by
  intro p hp
  exact (mem_union.mp hp).elim (hs p) (ht p)

theorem good.factors (n : ℕ) : good n.primeFactors :=
  fun _ h => Nat.prime_of_mem_primeFactors h

theorem good.pos {s : Finset ℕ} (hs : good s) : 0 < value s :=
  prod_pos fun _ h => (hs _ h).pos

theorem good.pf {s : Finset ℕ} (hs : good s) : (value s).primeFactors = s :=
  Nat.primeFactors_prod hs

theorem good.sq {s : Finset ℕ} (hs : good s) : Squarefree (value s) := by
  have h := Nat.squarefree_prod_primeFactors (value s)
  rw [hs.pf] at h
  exact h

theorem value_pf {n : ℕ} (hn : Squarefree n) : value n.primeFactors = n :=
  Nat.prod_primeFactors_of_squarefree hn

theorem value_dvd {s t : Finset ℕ} (h : s ⊆ t) : value s ∣ value t :=
  prod_dvd_prod_of_subset _ _ _ h

theorem dvd_value {a b : ℕ} (ha : Squarefree a) (hb : b ≠ 0) :
    a ∣ b ↔ a.primeFactors ⊆ b.primeFactors := by
  have h := Nat.prod_primeFactors_dvd_iff (n:=a) hb
  rwa [Nat.prod_primeFactors_of_squarefree ha] at h

theorem mem_family {s : Finset ℕ} {z : ℕ} :
    s ∈ family z ↔ good s ∧ value s ≤ z := by
  rw [family,mem_filter,mem_powerset]
  constructor
  · exact fun ⟨h,hle⟩ => ⟨fun p hp => (Nat.mem_primesLE.mp (h hp)).2,hle⟩
  · rintro ⟨hg,hle⟩
    refine ⟨?_,hle⟩
    intro p hp
    have hd : p ∣ value s := dvd_prod_of_mem (fun i => i) hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hg.pos hd).trans hle,hg p hp⟩

theorem sub_family {s t : Finset ℕ} {z : ℕ} (hs : s ∈ family z) (ht : t ⊆ s) :
    t ∈ family z := by
  obtain ⟨h,k⟩ := mem_family.mp hs
  exact mem_family.mpr ⟨h.sub ht,(Nat.le_of_dvd h.pos (value_dvd ht)).trans k⟩

theorem empty_family {z : ℕ} (hz : 1 ≤ z) : ∅ ∈ family z :=
  mem_family.mpr ⟨by simp [good],by simpa [value]⟩

theorem exchange (z : ℕ) (f : ℕ → ℝ) (hf : ∀ n ∈ Icc 1 z, ¬ Squarefree n → f n = 0) :
    ∑ n ∈ Icc 1 z, f n = ∑ s ∈ family z, f (value s) := by
  classical
  have hr : ∑ n ∈ Icc 1 z, f n = ∑ n ∈ (Icc 1 z).filter Squarefree, f n := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    intro n hn hs
    exact hf n hn (fun h => hs (mem_filter.mpr ⟨hn,h⟩))
  rw [hr,eq_comm]
  apply sum_bij (fun s _ => value s)
  · intro s hs
    obtain ⟨hg,hle⟩ := mem_family.mp hs
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hg.pos,hle⟩,hg.sq⟩
  · intro s hs t ht he
    exact (mem_family.mp hs).1.pf.symm.trans
      ((congrArg Nat.primeFactors he).trans (mem_family.mp ht).1.pf)
  · intro n hn
    obtain ⟨hm,hs⟩ := mem_filter.mp hn
    have he := value_pf hs
    exact ⟨n.primeFactors,mem_family.mpr ⟨good.factors _,he.trans_le (mem_Icc.mp hm).2⟩,he⟩
  · exact fun _ _ => rfl

theorem lcm_value {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    a.lcm b = value (a.primeFactors ∪ b.primeFactors) := by
  let s := a.primeFactors ∪ b.primeFactors
  have hs : good s := (good.factors a).union (good.factors b)
  apply Nat.dvd_antisymm
  · exact Nat.lcm_dvd
      ((dvd_value ha hs.pos.ne').mpr (by rw [hs.pf]; exact subset_union_left))
      ((dvd_value hb hs.pos.ne').mpr (by rw [hs.pf]; exact subset_union_right))
  · have hn : a.lcm b ≠ 0 := Nat.lcm_ne_zero ha.ne_zero hb.ne_zero
    apply (dvd_value hs.sq hn).mpr
    rw [hs.pf]
    exact union_subset (Nat.primeFactors_mono (Nat.dvd_lcm_left _ _) hn)
      (Nat.primeFactors_mono (Nat.dvd_lcm_right _ _) hn)

end
end PrimeFamilies

namespace LocalCounts
open Finset PrimeFamilies FiniteEnergy
noncomputable section

def theta (N p : ℕ) : ℝ := (if p ∣ N then 1 else 2) / (p:ℝ)
def odds (N p : ℕ) : ℝ := theta N p / (1-theta N p)
def density (N d : ℕ) : ℝ := ∏ p ∈ d.primeFactors, theta N p

def roots (N d : ℕ) := (range d).filter (fun r => r*r ≡ r*N [MOD d])

theorem theta_pos (N : ℕ) {p : ℕ} (hp : p.Prime) : 0 < theta N p := by
  have := hp.pos
  unfold theta
  split <;> positivity

theorem theta_le (N : ℕ) {p : ℕ} (_hp : p.Prime) : theta N p ≤ 2 / (p:ℝ) := by
  unfold theta
  split
  · exact div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
  · exact le_rfl

theorem theta_lt {N p : ℕ} (he : Even N) (hp : p.Prime) : theta N p < 1 := by
  have hpos : (0:ℝ) < p := by exact_mod_cast hp.pos
  have h₂ := hp.two_le
  unfold theta
  rw [div_lt_one hpos]
  split
  · exact_mod_cast hp.one_lt
  next h =>
    have hne : p ≠ 2 := fun h' => h (h'.symm ▸ even_iff_two_dvd.mp he)
    exact_mod_cast (show 2 < p by omega)

theorem odds_pos {N p : ℕ} (he : Even N) (hp : p.Prime) : 0 < odds N p :=
  div_pos (theta_pos N hp) (sub_pos.mpr (theta_lt he hp))

theorem root_congr {N d r s : ℕ} (h : r ≡ s [MOD d]) :
    (r*r ≡ r*N [MOD d]) ↔ (s*s ≡ s*N [MOD d]) :=
  ⟨fun h' => (h.mul h).symm.trans (h'.trans (h.mul_right N)),
   fun h' => (h.mul h).trans (h'.trans (h.mul_right N).symm)⟩

theorem root_prime (N : ℕ) {p : ℕ} (hp : p.Prime) :
    roots N p = {0,N % p} := by
  ext r
  simp only [roots,mem_filter,mem_range,mem_insert,mem_singleton]
  constructor
  · rintro ⟨hr,h⟩
    by_cases hd : p ∣ r
    · exact Or.inl (Nat.eq_zero_of_dvd_of_lt hd hr)
    · have h' : r ≡ N [MOD p] :=
        Nat.ModEq.cancel_left_of_coprime (hp.coprime_iff_not_dvd.mpr hd) h
      exact Or.inr (Eq.trans (Nat.mod_eq_of_lt hr).symm h')
  · rintro (rfl|rfl)
    · simp [hp.pos,Nat.ModEq]
    · exact ⟨Nat.mod_lt _ hp.pos,(Nat.mod_modEq N p).mul_left _⟩

theorem count_prime (N : ℕ) {p : ℕ} (hp : p.Prime) :
    ((roots N p).card:ℝ) = (p:ℝ) * theta N p := by
  have hpos : (0:ℝ) < p := by exact_mod_cast hp.pos
  rw [root_prime N hp,theta,mul_div_cancel₀ _ hpos.ne']
  by_cases h : p ∣ N
  · simp [h,Nat.mod_eq_zero_of_dvd h]
  · have hne : 0 ≠ N % p := Ne.symm (mt Nat.dvd_of_mod_eq_zero h)
    simp [h,hne]

theorem count_mul (N : ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : a.Coprime b) :
    (roots N (a*b)).card = (roots N a).card * (roots N b).card := by
  rw [← card_product]
  apply card_bij (fun r _ => (r % a, r % b))
  · intro r hr
    obtain ⟨_,h⟩ := mem_filter.mp hr
    obtain ⟨h₁,h₂⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hc).mpr h
    exact mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ ha),
        (root_congr (Nat.mod_modEq r a)).mpr h₁⟩,
       mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hb),
        (root_congr (Nat.mod_modEq r b)).mpr h₂⟩⟩
  · intro r hr s hs h
    have hh := (Nat.modEq_and_modEq_iff_modEq_mul (a:=r) (b:=s) hc).mp
      ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
    exact hh.eq_of_lt_of_lt (mem_range.mp (mem_filter.mp hr).1)
      (mem_range.mp (mem_filter.mp hs).1)
  · rintro ⟨r,s⟩ h
    obtain ⟨h₁,h₂⟩ := mem_product.mp h
    obtain ⟨hr,hra⟩ := mem_filter.mp h₁
    obtain ⟨hs,hsb⟩ := mem_filter.mp h₂
    obtain ⟨x,ha',hb'⟩ := Nat.chineseRemainder hc r s
    let y := x % (a*b)
    have ya : y ≡ r [MOD a] :=
      ((Nat.mod_modEq x (a*b)).of_dvd (dvd_mul_right _ _)).trans ha'
    have yb : y ≡ s [MOD b] :=
      ((Nat.mod_modEq x (a*b)).of_dvd (dvd_mul_left _ _)).trans hb'
    refine ⟨y,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt x (Nat.mul_pos ha hb)),?_⟩,?_⟩
    · exact (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
        ⟨(root_congr ya).mpr hra,(root_congr yb).mpr hsb⟩
    · exact Prod.ext (Eq.trans ya (Nat.mod_eq_of_lt (mem_range.mp hr)))
        (Eq.trans yb (Nat.mod_eq_of_lt (mem_range.mp hs)))

theorem count_value (N : ℕ) {s : Finset ℕ} (hs : good s) :
    ((roots N (value s)).card:ℝ) = (value s:ℝ) * ∏ p ∈ s, theta N p := by
  induction s using Finset.induction_on with
  | empty =>
    have h : roots N 1 = {0} := by ext x; rw [roots,mem_filter,mem_range,mem_singleton]; simp [Nat.ModEq]; rintro rfl; simp
    simp [value,h]
  | @insert p s hp ih =>
    have hpr := hs p (mem_insert_self _ _)
    have hs' := hs.sub (subset_insert p s)
    have hc : p.Coprime (value s) := Nat.Coprime.prod_right (fun i hi =>
      (Nat.coprime_primes hpr (hs' i hi)).mpr (fun h => hp (h.symm ▸ hi)))
    rw [show value (insert p s) = p * value s by simp [value,hp],
      count_mul N hpr.pos hs'.pos hc,Nat.cast_mul,Nat.cast_mul,
      count_prime N hpr,ih hs',prod_insert hp]
    ring

theorem count_blocks (N d k : ℕ) :
    (∑ r ∈ range (d*k), if r*r ≡ r*N [MOD d] then (1:ℝ) else 0) =
      (k:ℝ) * (roots N d).card := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,sum_range_add,ih,Nat.cast_succ,add_mul,one_mul]
    congr 1
    have h (i : ℕ) : d*k+i ≡ i [MOD d] := by
      rw [Nat.add_comm]; exact Nat.add_mul_mod_self_left i d k
    simp only [fun i => root_congr (N:=N) (h i),sum_boole,roots]

theorem joint_formula (N : ℕ) {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    joint N a b = ∏ p ∈ a.primeFactors ∪ b.primeFactors, theta N p := by
  have hs := (good.factors a).union (good.factors b)
  obtain ⟨k,hk⟩ := Nat.lcm_dvd_mul a b
  rw [lcm_value ha hb] at hk
  have hp : (0:ℝ) < (↑(a*b:ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.pos_of_ne_zero ha.ne_zero) (Nat.pos_of_ne_zero hb.ne_zero)
  unfold joint
  rw [div_eq_iff hp.ne']
  simp only [Nat.modEq_and_modEq_iff_modEq_lcm,lcm_value ha hb,hk,count_blocks,
    count_value N hs,Nat.cast_mul]
  ring

end
end LocalCounts

namespace SieveFamily
open Finset PrimeFamilies LocalCounts
noncomputable section

def weight (N : ℕ) (s : Finset ℕ) := ∏ p ∈ s, odds N p
def total (N z : ℕ) := ∑ s ∈ family z, weight N s
def above (N z : ℕ) (u : Finset ℕ) :=
  ∑ s ∈ family z, if u ⊆ s then weight N s else 0
def sign (s : Finset ℕ) := ∏ _ ∈ s, (-1:ℝ)

theorem abs_sign (s : Finset ℕ) : |sign s| = 1 := by simp [sign]

theorem sign_sq (s : Finset ℕ) : sign s ^ 2 = 1 := by
  rw [← sq_abs,abs_sign,one_pow]

theorem positive {N : ℕ} (he : Even N) {s : Finset ℕ} (hs : good s) :
    0 < weight N s := prod_pos (fun p hp => odds_pos he (hs p hp))

theorem total_pos {N z : ℕ} (he : Even N) (hz : 1 ≤ z) : 0 < total N z :=
  sum_pos (fun _ hs => positive he (mem_family.mp hs).1) ⟨∅,empty_family hz⟩

theorem above_nonneg {N : ℕ} (he : Even N) (z : ℕ) (u : Finset ℕ) :
    0 ≤ above N z u := by
  refine sum_nonneg (fun s hs => ?_)
  split
  · exact (positive he (mem_family.mp hs).1).le
  · exact le_rfl

theorem above_step {N : ℕ} (he : Even N) (z : ℕ) {u : Finset ℕ} {p : ℕ}
    (hp : p.Prime) (hpu : p ∉ u) :
    above N z (insert p u) ≤ theta N p * above N z u := by
  let S := (family z).filter (fun s => insert p u ⊆ s)
  let T := (family z).filter (fun s => u ⊆ s ∧ p ∉ s)
  have h (s : Finset ℕ) (hs : s ∈ S) : p ∈ s ∧ s.erase p ∈ T := by
    obtain ⟨hf,hu⟩ := mem_filter.mp hs
    obtain ⟨hm,hu'⟩ := insert_subset_iff.mp hu
    refine ⟨hm,mem_filter.mpr ⟨sub_family hf (erase_subset _ _),?_,notMem_erase _ _⟩⟩
    exact fun a ha => mem_erase.mpr ⟨fun h => hpu (h ▸ ha),hu' ha⟩
  have hi : Set.InjOn (fun s : Finset ℕ => s.erase p) ↑S := by
    intro s hs t ht hst
    exact (insert_erase (h s hs).1).symm.trans
      ((congrArg (insert p) hst).trans (insert_erase (h t ht).1))
  have hsum : ∑ s ∈ S, weight N s ≤ ∑ t ∈ T, odds N p * weight N t := by
    refine sum_le_sum_of_injOn (fun s => s.erase p) hi
      (image_subset_iff.mpr (fun s hs => (h s hs).2)) ?_ ?_
    · intro s hs
      exact (mul_prod_erase _ (odds N) (h s hs).1).symm.le
    · intro t ht _
      exact mul_nonneg (odds_pos he hp).le
        (positive he (mem_family.mp (mem_filter.mp ht).1).1).le
  have hid : (∑ t ∈ T, weight N t) = above N z u - above N z (insert p u) := by
    unfold T above
    rw [sum_filter,← sum_sub_distrib]
    refine sum_congr rfl (fun s _ => ?_)
    by_cases hu : u ⊆ s <;> by_cases hm : p ∈ s <;>
      simp [hu,hm,insert_subset_iff]
  have hs : (∑ s ∈ S, weight N s) = above N z (insert p u) := by
    unfold S above
    rw [sum_filter]
  rw [hs,← mul_sum,hid,odds,div_mul_eq_mul_div,le_div_iff₀
    (sub_pos.mpr (theta_lt he hp))] at hsum
  linarith

theorem above_le {N : ℕ} (he : Even N) (z : ℕ) {s : Finset ℕ} (hs : good s) :
    above N z s ≤ (∏ p ∈ s, theta N p) * total N z := by
  induction s using Finset.induction_on with
  | empty => simp [above,total]
  | @insert p s hp ih =>
    have hm := hs p (mem_insert_self _ _)
    rw [prod_insert hp,mul_assoc]
    exact (above_step he z hm hp).trans
      (mul_le_mul_of_nonneg_left (ih (hs.sub (subset_insert _ _))) (theta_pos N hm).le)

theorem alternating {z : ℕ} (u : Finset ℕ) {v : Finset ℕ} (hv : v ∈ family z) :
    (∑ t ∈ family z, if u ⊆ t ∧ t ⊆ v then sign t else 0) =
      if u = v then sign u else 0 := by
  by_cases h : u ⊆ v
  · have hh : ∑ t ∈ family z, (if u ⊆ t ∧ t ⊆ v then sign t else 0) =
        (∑ t ∈ (v \ u).powerset, sign t) * sign u := by
      rw [← sum_filter,sum_mul,eq_comm]
      apply sum_bij (fun t _ => t ∪ u)
      · intro t ht
        have h₁ := union_subset ((subset_sdiff.mp (mem_powerset.mp ht)).1) h
        exact mem_filter.mpr ⟨sub_family hv h₁,subset_union_right,h₁⟩
      · intro a ha b hb he
        have h₁ := (subset_sdiff.mp (mem_powerset.mp ha)).2
        have h₂ := (subset_sdiff.mp (mem_powerset.mp hb)).2
        ext i
        have hi := Finset.ext_iff.mp he i
        rw [mem_union,mem_union] at hi
        by_cases hu : i ∈ u
        · have hna : i ∉ a := fun e => disjoint_left.mp h₁ e hu
          have hnb : i ∉ b := fun e => disjoint_left.mp h₂ e hu
          simp [hna,hnb]
        · simpa [hu] using hi
      · intro t ht
        obtain ⟨_,h₁,h₂⟩ := mem_filter.mp ht
        refine ⟨t \ u,mem_powerset.mpr ?_,sdiff_union_of_subset h₁⟩
        exact fun i hi => mem_sdiff.mpr ⟨h₂ (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩
      · intro t ht
        exact (prod_union (f:=fun _ => (-1:ℝ)) (subset_sdiff.mp (mem_powerset.mp ht)).2).symm
    rw [hh]
    by_cases he : u = v
    · subst v
      simp [sign]
    · have hn : (v \ u).Nonempty :=
        nonempty_iff_ne_empty.mpr (mt sdiff_eq_empty_iff_subset.mp (fun hvu => he (Subset.antisymm h hvu)))
      rw [ite_eq_right he]
      unfold sign
      rw [← prod_one_add,prod_eq_zero hn.choose_spec (by norm_num),zero_mul]
  · have hne : u ≠ v := fun he => h (he.subset)
    rw [ite_eq_right hne]
    refine sum_eq_zero (fun t _ => ite_eq_right ?_)
    exact fun hu => h (hu.1.trans hu.2)

theorem inversion (N z : ℕ) (u : Finset ℕ) (hu : u ∈ family z) :
    (∑ t ∈ family z, if u ⊆ t then sign t * above N z t else 0) =
      sign u * weight N u := by
  calc
    _ = ∑ t ∈ family z, ∑ v ∈ family z,
        (if u ⊆ t ∧ t ⊆ v then sign t else 0) * weight N v := by
      refine sum_congr rfl (fun t _ => ?_)
      by_cases h : u ⊆ t
      · simp only [above,h,ite_true,true_and,mul_sum]
        refine sum_congr rfl (fun v _ => ?_)
        by_cases h' : t ⊆ v <;> simp [h']
      · simp [h]
    _ = ∑ v ∈ family z, if u = v then sign u * weight N v else 0 := by
      rw [sum_comm]
      refine sum_congr rfl (fun v hv => ?_)
      rw [← sum_mul,alternating u hv,ite_mul,zero_mul]
    _ = _ := by simp [hu]

end
end SieveFamily

namespace SieveDiagonal
open Finset PrimeFamilies LocalCounts SieveFamily SquareSieve FiniteEnergy
noncomputable section

def massTerm (N d : ℕ) : ℝ := if Squarefree d then weight N d.primeFactors else 0
def coef (N z d : ℕ) : ℝ :=
  if Squarefree d then
    sign d.primeFactors * above N z d.primeFactors / (density N d * total N z)
  else 0

theorem massTerm_sum (N z : ℕ) : ∑ l ∈ Icc 1 z, massTerm N l = total N z := by
  rw [exchange z _ (fun n _ hn => by simp [massTerm,hn])]
  refine sum_congr rfl (fun s hs => ?_)
  have h := (mem_family.mp hs).1
  simp [massTerm,h.sq,h.pf]

theorem density_pos (N d : ℕ) : 0 < density N d :=
  prod_pos (fun p hp => theta_pos N (good.factors d p hp))

variable {N z : ℕ} (he : Even N) (hz : 1 ≤ z)

include he hz in
theorem unit : coef N z 1 = 1 := by
  have hn := (total_pos he hz).ne'
  unfold total at hn
  simp [coef,sign,density,above,total,hn]

include he hz in
theorem bound (d : ℕ) : |coef N z d| ≤ 1 := by
  have hp := mul_pos (density_pos N d) (total_pos he hz)
  unfold coef
  split
  · rw [abs_div,abs_mul,SieveFamily.abs_sign,one_mul,abs_of_nonneg (above_nonneg he _ _),
      abs_of_pos hp,div_le_one hp]
    exact above_le he z (good.factors d)
  · simp

def coeffs {N z : ℕ} (he : Even N) (hz : 1 ≤ z) : Coeff z where
  pos := hz
  coeff := coef N z
  unit := unit he hz
  bound := fun d _ => bound he hz d

theorem common_sum (N : ℕ) {d e : ℕ} (hd : Squarefree d) (hdz : d ≤ z) (he0 : e ≠ 0) :
    (∑ l ∈ Icc 1 z, if l ∣ d ∧ l ∣ e then (massTerm N l)⁻¹ else 0) =
      ∏ p ∈ d.primeFactors ∩ e.primeFactors, (1 + (odds N p)⁻¹) := by
  have hdf : d.primeFactors ∈ family z :=
    mem_family.mpr ⟨good.factors d,(value_pf hd).trans_le hdz⟩
  have hf : (family z).filter (fun t => value t ∣ d ∧ value t ∣ e) =
      (d.primeFactors ∩ e.primeFactors).powerset := by
    ext t
    rw [mem_filter,mem_powerset,subset_inter_iff]
    constructor
    · rintro ⟨ht,htd,hte⟩
      have h := (mem_family.mp ht).1
      rw [dvd_value h.sq hd.ne_zero,h.pf] at htd
      rw [dvd_value h.sq he0,h.pf] at hte
      exact ⟨htd,hte⟩
    · rintro ⟨htd,hte⟩
      have h := (good.factors d).sub htd
      exact ⟨sub_family hdf htd,(dvd_value h.sq hd.ne_zero).mpr (h.pf.symm ▸ htd),
        (dvd_value h.sq he0).mpr (h.pf.symm ▸ hte)⟩
  rw [exchange z _ (fun n _ hn => by simp [massTerm,hn]),← sum_filter,hf,prod_one_add]
  refine sum_congr rfl (fun s hs => ?_)
  have h := (good.factors d).sub ((mem_powerset.mp hs).trans inter_subset_left)
  simp only [massTerm,h.sq,ite_true,h.pf,weight,prod_inv_distrib]

theorem local_count {N : ℕ} {d e : ℕ} (hd : Squarefree d) (hdz : d ≤ z) (he' : Squarefree e) :
    joint N d e = density N d * density N e *
      ∑ l ∈ Icc 1 z, if l ∣ d ∧ l ∣ e then (massTerm N l)⁻¹ else 0 := by
  rw [joint_formula N hd he',common_sum N hd hdz he'.ne_zero,density,density,
    ← prod_union_inter,mul_assoc,← prod_mul_distrib]
  have h : ∏ p ∈ d.primeFactors ∩ e.primeFactors, theta N p * (1 + (odds N p)⁻¹) = 1 := by
    apply prod_eq_one
    intro p hp
    have h₁ := good.factors d p (mem_inter.mp hp).1
    have h₂ := theta_pos N h₁
    rw [odds,inv_div]
    field_simp
    ring
  rw [h,mul_one]

include he hz in
theorem transform {l : ℕ} (hl : l ∈ Icc 1 z) :
    (∑ d ∈ Icc 1 z, if l ∣ d then coef N z d * density N d else 0)^2 =
    (massTerm N l / (∑ i ∈ Icc 1 z, massTerm N i))^2 := by
  rw [massTerm_sum]
  by_cases hs : Squarefree l
  · have hf : l.primeFactors ∈ family z :=
      mem_family.mpr ⟨good.factors l,(value_pf hs).trans_le (mem_Icc.mp hl).2⟩
    have h : (∑ d ∈ Icc 1 z, if l ∣ d then coef N z d * density N d else 0) =
        sign l.primeFactors * weight N l.primeFactors / total N z := by
      rw [exchange z _ (fun n _ hn => by simp [coef,hn]),← inversion N z _ hf,Finset.sum_div]
      refine sum_congr rfl (fun t ht => ?_)
      have hg := (mem_family.mp ht).1
      have hd := density_pos N (value t)
      have hp := total_pos he hz
      simp only [dvd_value hs hg.pos.ne',hg.pf]
      by_cases hlt : l.primeFactors ⊆ t
      · simp only [hlt,ite_true,coef,hg.sq,hg.pf]
        field_simp
      · simp [hlt]
    rw [h,div_pow,mul_pow,sign_sq,one_mul]
    simp [massTerm,hs,div_pow]
  · have h : (∑ d ∈ Icc 1 z, if l ∣ d then coef N z d * density N d else 0) = 0 := by
      refine sum_eq_zero (fun d _ => ?_)
      split
      · rename_i h
        have hd : ¬Squarefree d := fun hh => hs (hh.squarefree_of_dvd h)
        simp [coef,hd]
      · rfl
    simp [h,massTerm,hs]

def diagonal {N z : ℕ} (he : Even N) (hz : 1 ≤ z) : Diagonal N (coeffs he hz) where
  g := density N
  h := massTerm N
  nonneg := by
    intro l _
    unfold massTerm
    split
    · exact (positive he (good.factors l)).le
    · exact le_rfl
  positive := by rw [massTerm_sum]; exact total_pos he hz
  local_count := by
    intro d hd e _ hd' he'
    have h (n : ℕ) (hn : (coeffs he hz).coeff n ≠ 0) : Squarefree n := by
      by_contra hs
      exact hn (by simp [coeffs,coef,hs])
    exact local_count (h d hd') (mem_Icc.mp hd).2 (h e he')
  transform := fun _ hl => (transform he hz hl).le

theorem diagonal_mass {N z : ℕ} (he : Even N) (hz : 1 ≤ z) :
    (diagonal he hz).mass = total N z := massTerm_sum N z

end
end SieveDiagonal

namespace TruncatedProducts
open Finset PrimeFamilies Real
noncomputable section

def H (f : ℕ → ℝ) (s : Finset ℕ) := ∏ p ∈ s, (1 + f p)
def part (f : ℕ → ℝ) (s : Finset ℕ) (Y : ℝ) :=
  ∑ t ∈ s.powerset with (value t : ℝ) ≤ Y, ∏ p ∈ t, f p

theorem log_value {s : Finset ℕ} (hs : good s) :
    Real.log (value s) = ∑ p ∈ s, Real.log p := by
  rw [value,Nat.cast_prod,Real.log_prod]
  exact fun p hp => Nat.cast_ne_zero.mpr (hs p hp).ne_zero

theorem singleton_sum {s : Finset ℕ} {p : ℕ} (hp : p ∈ s)
    (f : ℕ → ℝ) (r : ℝ) (hr : f p = r * (1 + f p)) :
    (∑ t ∈ s.powerset, if p ∈ t then ∏ q ∈ t, f q else 0) = r * H f s := by
  have h : p ∉ s.erase p := notMem_erase p s
  conv_lhs => rw [← insert_erase hp,sum_powerset_insert h]
  have h0 : (∑ t ∈ (s.erase p).powerset, if p ∈ t then ∏ q ∈ t, f q else 0) = 0 := by
    refine sum_eq_zero (fun t ht => ?_)
    have hn : p ∉ t := fun hm => h (mem_powerset.mp ht hm)
    simp [hn]
  rw [h0,zero_add,H,← mul_prod_erase _ _ hp,← mul_assoc,← hr,prod_one_add,mul_sum]
  refine sum_congr rfl (fun t ht => ?_)
  have hn : p ∉ t := fun hm => h (mem_powerset.mp ht hm)
  simp [prod_insert hn]

theorem moment {s : Finset ℕ} (hs : good s) (f r : ℕ → ℝ)
    (hr : ∀ p ∈ s, f p = r p * (1 + f p)) :
    (∑ t ∈ s.powerset, Real.log (value t) * ∏ q ∈ t, f q) =
      (∑ p ∈ s, Real.log p * r p) * H f s := by
  calc
    _ = ∑ t ∈ s.powerset, ∑ p ∈ s, Real.log p *
        (if p ∈ t then ∏ q ∈ t, f q else 0) := by
      refine sum_congr rfl (fun t ht => ?_)
      have hu := mem_powerset.mp ht
      have he : s.filter (fun p => p ∈ t) = t := by
        ext p
        exact mem_filter.trans ⟨And.right,fun hp => ⟨hu hp,hp⟩⟩
      rw [log_value (hs.sub hu),sum_mul]
      simp only [mul_ite,mul_zero,← sum_filter,he]
    _ = _ := by
      rw [sum_comm,sum_mul]
      refine sum_congr rfl (fun p hp => ?_)
      rw [← mul_sum,singleton_sum hp f _ (hr p hp),mul_assoc]

theorem cut {s : Finset ℕ} (hs : good s) (f r : ℕ → ℝ) (hf : ∀ p ∈ s, 0 ≤ f p)
    (hr : ∀ p ∈ s, f p = r p * (1 + f p)) {Y : ℝ} (hY : 1 < Y)
    (hcut : 2 * (∑ p ∈ s, Real.log p * r p) ≤ Real.log Y) :
    H f s ≤ 2 * part f s Y := by
  have hy := Real.log_pos hY
  have ha : Real.log Y * H f s ≤
      (∑ t ∈ s.powerset, Real.log (value t) * ∏ q ∈ t, f q) +
      Real.log Y * part f s Y := by
    rw [H,prod_one_add,mul_sum,part,sum_filter,mul_sum,← sum_add_distrib]
    refine sum_le_sum (fun t ht => ?_)
    have hu := mem_powerset.mp ht
    have hn := (hs.sub hu).pos
    have hn' : (1:ℝ) ≤ value t := by exact_mod_cast hn
    have hw : 0 ≤ ∏ q ∈ t, f q := prod_nonneg (fun q hq => hf q (hu hq))
    split
    · exact le_add_of_nonneg_left (mul_nonneg (Real.log_nonneg hn') hw)
    · rename_i h
      rw [mul_zero,add_zero]
      exact mul_le_mul_of_nonneg_right (Real.log_le_log (by linarith) (le_of_not_ge h)) hw
  rw [moment hs f r hr] at ha
  have hH : 0 ≤ H f s := prod_nonneg (fun p hp => by linarith [hf p hp])
  apply le_of_mul_le_mul_left _ hy
  linarith [mul_le_mul_of_nonneg_right hcut hH]

end
end TruncatedProducts

namespace EulerBounds
open Finset PrimeFamilies TruncatedProducts
noncomputable section

def factor (p : ℕ) : ℝ := p / ((p:ℝ) - 1)
def E (s : Finset ℕ) := ∏ p ∈ s, factor p
def survivors (n : ℕ) (s : Finset ℕ) :=
  (Icc 1 n).filter (fun m => ∀ p ∈ s, ¬ p ∣ m)
def harm (n : ℕ) (s : Finset ℕ) := ∑ m ∈ survivors n s, (m:ℝ)⁻¹

theorem factor_ge {p : ℕ} (hp : p.Prime) : 1 ≤ factor p := by
  have h : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  rw [factor,le_div_iff₀ (by linarith)]
  linarith

theorem harm_step (n : ℕ) (s : Finset ℕ) {p : ℕ} (hp : p.Prime) :
    harm n s ≤ factor p * harm n (insert p s) := by
  let S := (survivors n s).filter (fun m => p ∣ m)
  have hi : Set.InjOn (fun m : ℕ => m / p) ↑S := by
    intro m hm k hk he
    exact (Nat.mul_div_cancel' (mem_filter.mp hm).2).symm.trans
      ((congrArg (p * ·) he).trans (Nat.mul_div_cancel' (mem_filter.mp hk).2))
  have hsum : (∑ m ∈ S, (m:ℝ)⁻¹) ≤ (p:ℝ)⁻¹ * harm n s := by
    rw [harm,mul_sum]
    refine sum_le_sum_of_injOn (fun m : ℕ => m / p) hi (image_subset_iff.mpr ?_) ?_ ?_
    · intro m hm
      obtain ⟨hs,hd⟩ := mem_filter.mp hm
      obtain ⟨hmn,hs'⟩ := mem_filter.mp hs
      obtain ⟨h1,h2⟩ := mem_Icc.mp hmn
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h1 hd) hp.pos,
        (Nat.div_le_self m p).trans h2⟩,fun q hq hh =>
          hs' q hq (hh.trans (Nat.div_dvd_of_dvd hd))⟩
    · intro m hm
      rw [← mul_inv,← Nat.cast_mul,Nat.mul_div_cancel' (mem_filter.mp hm).2]
    · intro m _ _
      positivity
  have ha : (∑ m ∈ S, (m:ℝ)⁻¹) + harm n (insert p s) = harm n s := by
    have hid : survivors n (insert p s) =
        (survivors n s).filter (fun m => ¬ p ∣ m) := by
      ext m
      simp [survivors,and_assoc,and_comm,and_left_comm]
    rw [harm,hid]
    exact sum_filter_add_sum_filter_not _ _ _
  have h : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  rw [inv_mul_eq_div,le_div_iff₀ (by linarith)] at hsum
  rw [factor,div_mul_eq_mul_div,le_div_iff₀ (by linarith)]
  linarith [congrArg (fun a : ℝ => a * p) ha]

theorem harmonic_sum (n : ℕ) : (harmonic n:ℝ) = ∑ k ∈ Icc 1 n, (k:ℝ)⁻¹ := by
  rw [harmonic_eq_sum_Icc]
  push_cast
  rfl

theorem harm_bound (n : ℕ) {s : Finset ℕ} (hs : good s) :
    (harmonic n:ℝ) ≤ E s * harm n s := by
  induction s using Finset.induction_on with
  | empty => simp [harmonic_sum,E,harm,survivors]
  | @insert p s hp ih =>
    have hg := hs.sub (subset_insert p s)
    have he : 0 ≤ E s := prod_nonneg (fun q hq => zero_le_one.trans (factor_ge (hg q hq)))
    rw [E,prod_insert hp,mul_comm (factor p),mul_assoc]
    exact (ih hg).trans
      (mul_le_mul_of_nonneg_left (harm_step n s (hs p (mem_insert_self _ _))) he)

theorem lower {n : ℕ} (hn : 1 ≤ n) : Real.log n ≤ E n.primesLE := by
  have hs : good n.primesLE := fun _ hp => (Nat.mem_primesLE.mp hp).2
  have h : survivors n n.primesLE = {1} := by
    ext k
    rw [survivors,mem_filter,mem_singleton]
    constructor
    · rintro ⟨hm,hf⟩
      by_contra hk
      have hp := Nat.minFac_prime hk
      have hle := (Nat.minFac_le (mem_Icc.mp hm).1).trans (mem_Icc.mp hm).2
      exact hf _ (Nat.mem_primesLE.mpr ⟨hle,hp⟩) (Nat.minFac_dvd k)
    · rintro rfl
      exact ⟨mem_Icc.mpr ⟨le_rfl,hn⟩,fun p hp => (hs p hp).not_dvd_one⟩
  have ha := harm_bound n hs
  simp [harm,h] at ha
  exact (Real.log_le_log (by positivity) (Nat.cast_le.mpr (Nat.le_succ n))).trans
    ((log_add_one_le_harmonic n).trans ha)


def corr (k : ℕ) : ℝ := (k:ℝ)^2 / ((k:ℝ)^2 - 1)
def recip (p : ℕ) := (p:ℝ)⁻¹

theorem corr_prod {n : ℕ} (hn : 1 ≤ n) :
    ∏ k ∈ Icc 2 n, corr k = 2 * n / ((n:ℝ) + 1) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [Icc_eq_empty_of_lt,corr]
  | succ n hn ih =>
    rw [prod_Icc_succ_top (by omega) _,ih,corr,Nat.cast_succ]
    have h : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have h' : 0 < ((n:ℝ) + 1)^2 - 1 := by nlinarith
    field_simp
    ring

theorem compare {s : Finset ℕ} (hs : good s) {n : ℕ} (hn : 1 ≤ n)
    (hle : ∀ p ∈ s, p ≤ n) : E s ≤ H recip s * 2 := by
  have ha : E s = H recip s * ∏ k ∈ s, corr k := by
    rw [E,H,← prod_mul_distrib]
    refine prod_congr rfl (fun p hp => ?_)
    have h : 1 < (p:ℝ) := by exact_mod_cast (hs p hp).one_lt
    have h' : 0 < (p:ℝ)^2 - 1 := by nlinarith
    rw [factor,recip,corr]
    field_simp
    ring
  rw [ha]
  apply mul_le_mul_of_nonneg_left
  · have h : s ⊆ Icc 2 n := fun p hp => mem_Icc.mpr ⟨(hs p hp).two_le,hle p hp⟩
    calc
      _ ≤ ∏ k ∈ Icc 2 n, corr k := by
        have hc (k : ℕ) (hk : k ∈ Icc 2 n) : 1 ≤ corr k := by
          have h' : 2 ≤ (k:ℝ) := by exact_mod_cast (mem_Icc.mp hk).1
          rw [corr,le_div_iff₀ (by nlinarith)]
          linarith
        exact prod_le_prod_of_subset_of_one_le₀ h
          (fun k hk => zero_le_one.trans (hc k (h hk))) (fun k hk _ => hc k hk)
      _ ≤ 2 := by rw [corr_prod hn,div_le_iff₀ (by positivity)]; linarith
  · exact prod_nonneg (fun p _ => by unfold recip; positivity)

theorem part_le {s : Finset ℕ} (hs : good s) {Y : ℝ} (hY : 1 ≤ Y) :
    part recip s Y ≤ 1 + Real.log Y := by
  apply le_trans _ (harmonic_floor_le_one_add_log Y hY)
  rw [harmonic_sum,part]
  have hg (t : Finset ℕ) (ht : t ∈ s.powerset.filter (fun t => (value t:ℝ) ≤ Y)) :
      good t := hs.sub (mem_powerset.mp (mem_filter.mp ht).1)
  refine sum_le_sum_of_injOn value ?_ (image_subset_iff.mpr ?_) ?_ ?_
  · intro a ha b hb hab
    exact (hg a ha).pf.symm.trans ((congrArg Nat.primeFactors hab).trans (hg b hb).pf)
  · intro t ht
    exact mem_Icc.mpr ⟨(hg t ht).pos,Nat.le_floor (mem_filter.mp ht).2⟩
  · intro t _
    simp only [value,Nat.cast_prod,recip,prod_inv_distrib,le_refl]
  · intro k _ _
    positivity

end
end EulerBounds

namespace FactorLoss
open Finset Filter Real PrimeFamilies TruncatedProducts EulerBounds PrimeBand
noncomputable section

def W (s : Finset ℕ) := ∑ p ∈ s, Real.log p / p

theorem logsum_le : ∀ᶠ x : ℝ in atTop, W (primes x) ≤ 3 * Real.log x := by
  obtain ⟨K,hK,h⟩ := weight_bounds
  have hk : 0 ≤ K := by linarith
  have hl := Real.log_nonneg (show 1 ≤ K by linarith)
  filter_upwards [eventually_ge_atTop K,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (W (primes K) + 4))]
    with x hx hlog
  have hs : primes K ⊆ primes x := by
    intro p hp
    obtain ⟨hp',hpr⟩ := (mem_primes hk).mp hp
    exact (mem_primes (hk.trans hx)).mpr ⟨hp'.trans hx,hpr⟩
  have hw := (h K le_rfl x hx).2
  have he : weight K x + W (primes K) = W (primes x) := sum_sdiff hs
  linarith

theorem split_bound {N : ℕ} {L : ℝ} (hn : 1 ≤ N) (hL : 0 < L) :
    W N.primeFactors ≤ W (primes L) + Real.log N / L := by
  let S := N.primeFactors.filter (fun p : ℕ => (p:ℝ) ≤ L)
  have hsf : S ⊆ N.primeFactors := filter_subset _ _
  have h₁ : W S ≤ W (primes L) := by
    refine sum_le_sum_of_subset_of_nonneg ?_
      (fun p _ _ => div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p))
    intro p hp
    obtain ⟨hm,hp'⟩ := mem_filter.mp hp
    exact (mem_primes hL.le).mpr ⟨hp',Nat.prime_of_mem_primeFactors hm⟩
  have hv := good.factors N
  have hlog : ∑ p ∈ N.primeFactors, Real.log p ≤ Real.log N := by
    rw [← log_value hv]
    exact Real.log_le_log (Nat.cast_pos.mpr hv.pos)
      (Nat.cast_le.mpr (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd N)))
  have h₂ : W (N.primeFactors \ S) ≤ Real.log N / L := by
    calc
      _ ≤ ∑ p ∈ N.primeFactors \ S, Real.log p / L := by
        refine sum_le_sum (fun p hp => ?_)
        obtain ⟨hm,hp'⟩ := mem_sdiff.mp hp
        exact div_le_div_of_nonneg_left (Real.log_natCast_nonneg _) hL
          (le_of_not_ge fun h => hp' (mem_filter.mpr ⟨hm,h⟩))
      _ ≤ _ := by
        rw [← Finset.sum_div]
        exact div_le_div_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg sdiff_subset
          (fun p _ _ => Real.log_natCast_nonneg p)).trans hlog) hL.le
  have hid : W (N.primeFactors \ S) + W S = W N.primeFactors := sum_sdiff hsf
  linarith

theorem upper : ∀ᶠ N : ℕ in atTop, E N.primeFactors ≤ 36 * Real.log (Real.log N) := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 1,ht.eventually (eventually_ge_atTop 2),
    ht.eventually logsum_le, (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1)]
    with N hn hL hw hell
  let L := Real.log N
  change 2 ≤ L at hL
  change 1 ≤ Real.log L at hell
  change W (primes L) ≤ 3 * Real.log L at hw
  have hL' : 0 < L := by linarith
  have hb : W N.primeFactors ≤ 4 * Real.log L := by
    have h := split_bound hn hL'
    change W N.primeFactors ≤ W (primes L) + L / L at h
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
  have hp := part_le (good.factors N) hY.le
  rw [Real.log_pow] at hp
  norm_num at hp
  change E N.primeFactors ≤ 36 * Real.log L
  linarith

end
end FactorLoss

namespace SieveMass
open Finset PrimeFamilies TruncatedProducts EulerBounds LocalCounts SieveFamily
noncomputable section

theorem odds_identity {N p : ℕ} (he : Even N) (hp : p.Prime) :
    1 + odds N p = 1 / (1 - theta N p) := by
  have h := sub_pos.mpr (theta_lt he hp)
  rw [odds]
  field_simp
  ring

theorem compare_one {N p : ℕ} (he : Even N) (hp : p.Prime) :
    (factor p)^2 ≤ (1 + odds N p) * (if p ∣ N then factor p else 1) := by
  have h : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have h' := theta_lt he hp
  rw [odds_identity he hp,theta,factor]
  by_cases hd : p ∣ N
  · simp only [hd,ite_true]
    have ht : 0 < 1 - 1 / (p:ℝ) := by
      apply sub_pos.mpr
      rw [div_lt_one (by linarith)]
      exact h
    field_simp
    apply le_of_eq
    ring
  · simp only [hd,ite_false,mul_one]
    simp only [theta,hd,ite_false] at h'
    have ht := sub_pos.mpr h'
    rw [le_div_iff₀ ht]
    field_simp
    nlinarith

theorem compare_prod {N t : ℕ} (he : Even N) (hn : 1 ≤ N) :
    (E t.primesLE)^2 ≤ H (odds N) t.primesLE * E N.primeFactors := by
  have hs : good t.primesLE := fun _ hp => (Nat.mem_primesLE.mp hp).2
  have hw : 0 ≤ H (odds N) t.primesLE := prod_nonneg
    (fun p hp => add_nonneg zero_le_one (odds_pos he (hs p hp)).le)
  calc
    _ ≤ ∏ p ∈ t.primesLE, (1 + odds N p) * (if p ∣ N then factor p else 1) := by
      rw [E,← prod_pow]
      exact prod_le_prod₀ (fun p _ => sq_nonneg _) (fun p hp => compare_one he (hs p hp))
    _ ≤ _ := by
      rw [prod_mul_distrib,← prod_filter]
      apply mul_le_mul_of_nonneg_left _ hw
      apply prod_le_prod_of_subset_of_one_le₀
      · intro p hp
        obtain ⟨hm,hd⟩ := mem_filter.mp hp
        exact Nat.mem_primeFactors.mpr ⟨hs p hm,hd,by omega⟩
      · intro p hp
        exact zero_le_one.trans (factor_ge (hs p (mem_filter.mp hp).1))
      · exact fun p hp _ => factor_ge (good.factors _ p hp)

theorem truncated {N t : ℕ} (he : Even N) (ht : 1 < t)
    (hsum : FactorLoss.W t.primesLE ≤ 3 * Real.log t) :
    H (odds N) t.primesLE ≤ 2 * total N (t^16) := by
  have hs : good t.primesLE := fun _ hp => (Nat.mem_primesLE.mp hp).2
  have hl : 0 < Real.log t := Real.log_pos (by exact_mod_cast ht)
  have hY : (1:ℝ) < ((t^16:ℕ):ℝ) := by exact_mod_cast one_lt_pow₀ ht (by decide : 16 ≠ 0)
  have hw : (∑ p ∈ t.primesLE, Real.log p * theta N p) ≤ 2 * FactorLoss.W t.primesLE := by
    rw [FactorLoss.W,mul_sum]
    refine sum_le_sum (fun p hp => ?_)
    rw [← mul_div_assoc,mul_comm (2:ℝ),mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (theta_le N (hs p hp)) (Real.log_natCast_nonneg p)
  have hcut : 2 * (∑ p ∈ t.primesLE, Real.log p * theta N p) ≤
      Real.log ((t^16:ℕ):ℝ) := by
    rw [Nat.cast_pow,Real.log_pow]
    norm_num
    linarith
  have hrel (p : ℕ) (hp : p ∈ t.primesLE) :
      odds N p = theta N p * (1 + odds N p) := by
    rw [odds_identity he (hs p hp),odds,mul_one_div]
  apply le_trans (cut hs _ _ (fun p hp => (odds_pos he (hs p hp)).le) hrel hY hcut)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold part total weight
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ h _ => (positive he (mem_family.mp h).1).le)
  intro s h
  obtain ⟨hm,hle⟩ := mem_filter.mp h
  exact mem_family.mpr ⟨hs.sub (mem_powerset.mp hm),Nat.cast_le.mp hle⟩

theorem lower_bound {N t : ℕ} (he : Even N) (hn : 1 ≤ N) (ht : 1 < t)
    (hsum : FactorLoss.W t.primesLE ≤ 3 * Real.log t)
    (hE : E N.primeFactors ≤ 36 * Real.log (Real.log N)) :
    (Real.log t)^2 ≤ 72 * total N (t^16) * Real.log (Real.log N) := by
  have h := lower ht.le
  have ha := pow_le_pow_left₀ (Real.log_natCast_nonneg _) h 2
  have hb : 0 ≤ E N.primeFactors := prod_nonneg
    (fun p hp => zero_le_one.trans (factor_ge (good.factors N p hp)))
  have hc := total_pos he (one_le_pow₀ ht.le (n:=16))
  have hd := mul_le_mul (truncated he ht hsum) hE hb (by positivity)
  exact (ha.trans (compare_prod he hn)).trans (hd.trans_eq (by ring))

end
end SieveMass

namespace ExplicitCertificates
open Finset Filter Real CharacterTransfer SwapAveraging PairedAsymptotic PairedBound
  SieveDiagonal SieveFamily
open scoped Topology
noncomputable section

def cutoff (N : ℕ) := ⌊Real.exp (Real.log N / 512)⌋₊

theorem level {N : ℕ} (hn : 1 ≤ N) :
    (((cutoff N ^ 16)^2:ℕ):ℝ)^8 ≤ Real.sqrt N := by
  apply Real.le_sqrt_of_sq_le
  rw [Nat.cast_pow,Nat.cast_pow,← pow_mul,← pow_mul,← pow_mul]
  have hx := Real.exp_pos (Real.log N / 512)
  calc
    _ ≤ (Real.exp (Real.log N / 512)) ^ (16*2*8*2) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hx.le) _
    _ = (N:ℝ) := by
      rw [← Real.exp_nat_mul]
      have he : ((↑(16*2*8*2:ℕ)):ℝ) * (Real.log N / 512) = Real.log N := by
        norm_num
        ring
      rw [he,Real.exp_log (by positivity)]

theorem certificates : FiniteEnergy.Certificates := by
  refine ⟨72 * 1024^2,by norm_num,?_⟩
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hx : Tendsto (fun N : ℕ => Real.exp (Real.log N / 512)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (hl.atTop_div_const (by norm_num : (0:ℝ) < 512))
  have ht : Tendsto cutoff atTop atTop := tendsto_nat_floor_atTop.comp hx
  have hw := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp ht
  filter_upwards [eventually_ge_atTop 1,FactorLoss.upper,hl.eventually (eventually_ge_atTop 1024),
    hx.eventually (eventually_ge_atTop 2),ht.eventually (eventually_gt_atTop 1),
    hw.eventually FactorLoss.logsum_le] with N hn hE hL hX ht' hs
  intro he
  change 1024 ≤ Real.log N at hL
  change FactorLoss.W (PrimeBand.primes (cutoff N)) ≤ 3 * Real.log (cutoff N) at hs
  rw [PrimeBand.primes,Nat.floor_natCast] at hs
  have h₁ := (PrimeBand.log_floor hX).1
  rw [Real.log_exp] at h₁
  change Real.log N / 512 - 1 ≤ Real.log (cutoff N) at h₁
  have h₂ : Real.log N ≤ 1024 * Real.log (cutoff N) := by linarith
  have h₃ := SieveMass.lower_bound he hn ht' hs hE
  have hz : 1 ≤ cutoff N ^ 16 := one_le_pow₀ ht'.le
  refine ⟨cutoff N ^ 16,coeffs he hz,diagonal he hz,level hn,?_⟩
  have hpos := total_pos he hz
  have hp : 0 < Real.log N := by linarith
  rw [diagonal_mass,div_le_div_iff₀ hpos (sq_pos_of_pos hp)]
  have h₄ := pow_le_pow_left₀ hp.le h₂ 2
  linarith

theorem supply : Supply := FiniteEnergy.supply certificates

theorem active_estimate {C : ℝ} (hC : 0 ≤ C) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
        ((Restorable.active N D A).card:ℝ) ≤ L * scale N :=
  Restorable.active_estimate certificates hC

theorem no_free_estimate {C : ℝ} (hC : 0 ≤ C) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∀ D A : Finset ℕ, Shape N D A → Tests C N D A → Restorable.free N D A = ∅ →
        (D.card:ℝ) ≤ L * scale N := Restorable.no_free_estimate certificates hC

theorem representation_estimate {C : ℝ} (hC : 0 ≤ C) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
        ((representations N).card:ℝ) ≤ M * scale N :=
  PairedAsymptotic.representation_estimate supply hC

theorem exact_free : SemiprimeReduction.Published ↔ Restorable.FreeClaim :=
  Restorable.exact_free certificates

theorem rare {C : ℝ} (hC : 0 ≤ C) :
    Tendsto (fun X : ℕ => ((PairFrequency.hits C X).card:ℝ) / (X.primeCounting:ℝ)^2)
      atTop (𝓝 0) := PairFrequency.rare certificates hC

end
end ExplicitCertificates
