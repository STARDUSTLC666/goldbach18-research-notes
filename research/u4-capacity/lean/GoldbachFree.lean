import GoldbachDensity

/-!
# Marked sieve bounds and reflected divisor classes for Goldbach U4

The new pointwise and mean bounds are in LocalCapacity.
ReflectedCounts.discard controls all relevant divisor classes simultaneously.
FreeReduction.exact_remaining proves an equivalence. The right side remains open.
-/

/-!
# Rows of the sieve quadratic form selected by divisibility
-/
namespace MarkedRows
open Finset PrimeFamilies SieveDiagonal SieveFamily LocalCounts FiniteEnergy
noncomputable section

def select (N z p d : ℕ) := if p ∣ d then coef N z d else 0

def formAt (N z p : ℕ) : ℝ :=
  ∑ d ∈ Icc 1 z, ∑ e ∈ Icc 1 z, select N z p d * select N z p e * joint N d e

def row (N z p l d : ℕ) := if l ∣ d then select N z p d * density N d else 0

theorem support {N z p d : ℕ} (h : select N z p d ≠ 0) : Squarefree d := by
  by_contra hn
  exact h (by simp [select,coef,hn])

theorem diagonalize (N z p : ℕ) :
    formAt N z p = ∑ l ∈ Icc 1 z, (massTerm N l)⁻¹ * (∑ d ∈ Icc 1 z, row N z p l d)^2 := by
  let S := Icc 1 z
  let F := fun d e l => (massTerm N l)⁻¹ * row N z p l d * row N z p l e
  have entry (d : ℕ) (hd : d ∈ S) (e : ℕ) (_he : e ∈ S) :
      select N z p d * select N z p e * joint N d e = ∑ l ∈ S, F d e l := by
    by_cases hd' : select N z p d = 0
    · simp [hd',F,row]
    by_cases he' : select N z p e = 0
    · simp [he',F,row]
    rw [SieveDiagonal.local_count (support hd') (mem_Icc.mp hd).2 (support he'),← mul_assoc,mul_sum]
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
      rw [sq,← mul_assoc,mul_sum (Icc 1 z) _ ((massTerm N l)⁻¹),sum_mul]
      exact sum_congr rfl (fun _ _ => (mul_sum _ _ _).symm)

theorem transform {N z p : ℕ} (he : Even N) (hz : 1 ≤ z) (hp : p.Prime)
    {s : Finset ℕ} (hs : good s) :
    (∑ d ∈ Icc 1 z, row N z p (value s) d)^2 =
      if insert p s ∈ family z then (weight N (insert p s) / total N z)^2 else 0 := by
  have hin : good (insert p s) := by
    intro q hq
    rcases mem_insert.mp hq with h|h
    · exact h.symm ▸ hp
    · exact hs _ h
  have hps : Squarefree p := by
    have hg : good {p} := fun q hq => by simpa [mem_singleton.mp hq] using hp
    simpa [value] using hg.sq
  have heq : p.lcm (value s) = value (insert p s) := by
    rw [lcm_value hps hs.sq,hp.primeFactors,hs.pf,singleton_union]
  have hr (d : ℕ) : row N z p (value s) d =
      if value (insert p s) ∣ d then coef N z d * density N d else 0 := by
    simp only [← heq,Nat.lcm_dvd_iff,row,select]
    by_cases h₁ : p ∣ d <;> by_cases h₂ : value s ∣ d <;> simp [h₁,h₂]
  simp_rw [hr]
  split
  next h =>
    have hm := mem_Icc.mpr ⟨hin.pos,(mem_family.mp h).2⟩
    rw [SieveDiagonal.transform he hz hm,massTerm_sum]
    simp [massTerm,hin.sq,hin.pf]
  next h =>
    rw [sum_eq_zero,sq,zero_mul]
    intro d hd
    have hnd : ¬ value (insert p s) ∣ d := fun hh =>
      h (mem_family.mpr ⟨hin,(Nat.le_of_dvd (mem_Icc.mp hd).1 hh).trans (mem_Icc.mp hd).2⟩)
    simp [hnd]


theorem face_sum (N z p : ℕ) :
    (∑ s ∈ family z, if p ∉ s ∧ insert p s ∈ family z then weight N (insert p s) else 0)
      = above N z {p} := by
  unfold above
  simp only [singleton_subset_iff]
  rw [← sum_filter,← sum_filter]
  apply sum_bij (fun s _ => insert p s)
  · intro s hs
    exact mem_filter.mpr ⟨(mem_filter.mp hs).2.2,mem_insert_self _ _⟩
  · intro s hs t ht h
    have h₁ := (mem_filter.mp hs).2.1
    have h₂ := (mem_filter.mp ht).2.1
    simpa [h₁,h₂] using congrArg (fun u : Finset ℕ => u.erase p) h
  · intro t ht
    obtain ⟨hm,hp⟩ := mem_filter.mp ht
    exact ⟨t.erase p,mem_filter.mpr ⟨sub_family hm (erase_subset _ _),notMem_erase _ _,
      by rwa [insert_erase hp]⟩,insert_erase hp⟩
  · intro s _
    rfl

theorem formula {N z p : ℕ} (he : Even N) (hz : 1 ≤ z) (hp : p.Prime) :
    formAt N z p = (1 + odds N p) * above N z {p} / total N z ^ 2 := by
  have hG := total_pos he hz
  rw [diagonalize,exchange z _ (fun n _ hn => by simp [massTerm,hn])]
  have term (s : Finset ℕ) (hs : s ∈ family z) :
      (massTerm N (value s))⁻¹ * (∑ d ∈ Icc 1 z, row N z p (value s) d)^2 =
        ((if p ∈ s then weight N s else 0) +
        odds N p * (if p ∉ s ∧ insert p s ∈ family z then weight N (insert p s) else 0)) /
          total N z ^ 2 := by
    have hg := (mem_family.mp hs).1
    have hw := positive he hg
    rw [transform he hz hp hg]
    simp only [massTerm,hg.sq,hg.pf,ite_true]
    by_cases hm : p ∈ s
    · simp only [hm,insert_eq_of_mem hm,hs,ite_true,not_true_eq_false,false_and,ite_false,
        mul_zero,add_zero]
      field_simp
    · by_cases ht : insert p s ∈ family z
      · have hi : weight N (insert p s) = odds N p * weight N s := prod_insert hm
        simp only [hm,ht,hi,ite_true,ite_false,not_false_eq_true,true_and,zero_add]
        field_simp
      · simp [ht,hm]
  rw [sum_congr rfl term,← Finset.sum_div,sum_add_distrib,← mul_sum,face_sum,add_mul,one_mul]
  simp only [above,singleton_subset_iff]

theorem odds_le {N p : ℕ} (he : Even N) (hp : p.Prime) : odds N p ≤ 6 / (p:ℝ) := by
  have h : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have ht : theta N p ≤ 2/3 := by
    by_cases hm : p = 2
    · subst p
      norm_num [theta,even_iff_two_dvd.mp he]
    · have h3 : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p from by have := hp.two_le; omega)
      exact (theta_le N hp).trans (by gcongr)
  calc
    _ ≤ (2 / (p:ℝ)) / (1/3) :=
      div_le_div₀ (by positivity) (theta_le N hp) (by norm_num) (by linarith)
    _ = _ := by ring

theorem bound {N z p : ℕ} (he : Even N) (hz : 1 ≤ z) (hp : p.Prime) :
    formAt N z p ≤ (6 / (p:ℝ)) / total N z := by
  have hg : good {p} := fun q hq => by simpa [mem_singleton.mp hq] using hp
  have ha := above_le he z hg
  rw [prod_singleton] at ha
  have hG := total_pos he hz
  have ho := odds_pos he hp
  rw [formula he hz hp]
  calc
    _ ≤ (1 + odds N p) * (theta N p * total N z) / total N z ^ 2 := by gcongr
    _ = odds N p / total N z := by
      rw [← mul_assoc,mul_comm (1 + odds N p),SieveMass.odds_identity he hp,mul_one_div,← odds]
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (odds_le he hp) hG.le

theorem original_bound {N z : ℕ} (he : Even N) (hz : 1 ≤ z) :
    formAt N z 1 ≤ 1 / total N z := by
  have h := (diagonal he hz).bound
  rw [energy_formula,diagonal_mass] at h
  simpa only [formAt,select,one_dvd,ite_true,form,coeffs] using h

end
end MarkedRows

/-!
# A nonnegative sum of squares with a separate term for each selected prime
-/
namespace MarkedKernel
open Finset PrimeFamilies SieveDiagonal SieveFamily MarkedRows
  PeriodicSieve FiniteEnergy SquareSieve DivisorMoments
noncomputable section

def atom (N z p d n : ℕ) : ℝ :=
  if n*n ≡ n*N [MOD d] then select N z p d else 0

def linear (N z p n : ℕ) := ∑ d ∈ Icc 1 z, atom N z p d n

def packet (N z p q n : ℕ) :=
  ∑ d ∈ Icc 1 z, ∑ e ∈ Icc 1 z,
    if d*e = q then atom N z p d n * atom N z p e n else 0

def combined (N z : ℕ) (B : Finset ℕ) (q n : ℕ) :=
  ∑ p ∈ insert 1 B, packet N z p q n

theorem atom_dvd {N n : ℕ} (hn : n ≤ N) (z p d : ℕ) :
    atom N z p d n = if d ∣ n*(N-n) then select N z p d else 0 := by
  unfold atom
  simp only [Nat.modEq_iff_dvd' (Nat.mul_le_mul_left n hn),Nat.mul_sub]

theorem atom_period (N z p d : ℕ) : PeriodicAt d (atom N z p d) := by
  intro n m h
  simp only [atom,LocalCounts.root_congr (N:=N) h]

theorem atom_bound {N z : ℕ} (he : Even N) (hz : 1 ≤ z) (p n d : ℕ) :
    |atom N z p d n| ≤ 1 := by
  unfold atom select
  split_ifs
  · exact SieveDiagonal.bound he hz d
  all_goals norm_num

theorem packet_period (N z p q : ℕ) : PeriodicAt q (packet N z p q) := by
  intro n m h
  unfold packet
  refine sum_congr rfl (fun d _ => sum_congr rfl (fun e _ => ?_))
  split
  next hq =>
    subst q
    rw [atom_period N z p d n m (h.of_dvd (dvd_mul_right _ _)),
        atom_period N z p e n m (h.of_dvd (dvd_mul_left _ _))]
  · rfl

theorem packet_bound {N z : ℕ} (he : Even N) (hz : 1 ≤ z) (p q n : ℕ) :
    |packet N z p q n| ≤ (z:ℝ)^2 := by
  have h (d : ℕ) : |∑ e ∈ Icc 1 z, (if d*e = q then
      atom N z p d n * atom N z p e n else 0)| ≤ (z:ℝ) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hh := sum_le_card_nsmul (Icc 1 z)
      (fun e => |if d*e = q then atom N z p d n * atom N z p e n else 0|) 1 (by
        intro e _
        split
        · rw [abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) (atom_bound he hz p n d)).trans
            (atom_bound he hz p n e)
        · norm_num)
    simpa using hh
  unfold packet
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun d _ => h d)).trans ?_)
  simp [sq]

theorem square (N z p n : ℕ) :
    ∑ q ∈ Icc 1 (z^2), packet N z p q n = (linear N z p n)^2 := by
  unfold packet linear
  rw [sum_comm,sq (∑ d ∈ Icc 1 z, atom N z p d n),sum_mul]
  refine sum_congr rfl (fun d hd => ?_)
  rw [sum_comm,mul_sum]
  refine sum_congr rfl (fun e he => ?_)
  have hm : d*e ∈ Icc 1 (z^2) := by
    obtain ⟨hd₁,hd₂⟩ := mem_Icc.mp hd
    obtain ⟨he₁,he₂⟩ := mem_Icc.mp he
    exact mem_Icc.mpr ⟨Nat.mul_pos hd₁ he₁,by rw [sq]; exact Nat.mul_le_mul hd₂ he₂⟩
  simp [hm]

theorem value (N z : ℕ) (B : Finset ℕ) (n : ℕ) :
    ∑ q ∈ Icc 1 (z^2), combined N z B q n = ∑ p ∈ insert 1 B, (linear N z p n)^2 := by
  unfold combined
  rw [sum_comm]
  exact sum_congr rfl (fun p _ => square N z p n)

theorem tags {z : ℕ} (hz : 1 ≤ z) {B : Finset ℕ} (hb : B ⊆ z.primesLE) :
    (insert 1 B).card ≤ z := by
  have h : insert 1 B ⊆ Icc 1 z := by
    intro p hp
    rcases mem_insert.mp hp with h|h
    · exact h.symm ▸ mem_Icc.mpr ⟨le_rfl,hz⟩
    obtain ⟨h₁,h₂⟩ := Nat.mem_primesLE.mp (hb h)
    exact mem_Icc.mpr ⟨h₂.pos,h₁⟩
  simpa using card_le_card h

def kernel {N z : ℕ} (he : Even N) (hz : 1 ≤ z) {B : Finset ℕ}
    (hb : B ⊆ z.primesLE) : Kernel (z^2) where
  term := combined N z B
  periodic q _ := by
    intro m n h
    exact sum_congr rfl (fun p _ => packet_period N z p q m n h)
  bound q _ n := by
    unfold combined
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun p _ => packet_bound he hz p q n)).trans ?_)
    rw [sum_const,nsmul_eq_mul,Nat.cast_pow,sq ((z:ℝ)^2)]
    have hh := (tags hz hb).trans (le_self_pow₀ hz (by decide : 2 ≠ 0))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (sq_nonneg _)
  positive n := by
    rw [value]
    exact sum_nonneg (fun p _ => sq_nonneg _)

theorem energy_formula (N z p : ℕ) :
    (∑ q ∈ Icc 1 (z^2), mean q (packet N z p q)) = formAt N z p := by
  let u := fun q d e r : ℕ =>
    if d*e = q then atom N z p d r * atom N z p e r else 0
  have he (q : ℕ) : mean q (packet N z p q) =
      ∑ d ∈ Icc 1 z, ∑ e ∈ Icc 1 z, (∑ r ∈ range q, u q d e r) / q := by
    unfold mean packet
    rw [sum_comm,Finset.sum_div]
    refine sum_congr rfl (fun d _ => ?_)
    rw [sum_comm,Finset.sum_div]
  have h (d e : ℕ) (hd : d ∈ Icc 1 z) (he' : e ∈ Icc 1 z) :
      (∑ q ∈ Icc 1 (z^2), (∑ r ∈ range q, u q d e r) / q) =
        select N z p d * select N z p e * joint N d e := by
    have hm : d*e ∈ Icc 1 (z^2) := by
      obtain ⟨hd₁,hd₂⟩ := mem_Icc.mp hd
      obtain ⟨he₁,he₂⟩ := mem_Icc.mp he'
      exact mem_Icc.mpr ⟨Nat.mul_pos hd₁ he₁,by rw [sq]; exact Nat.mul_le_mul hd₂ he₂⟩
    rw [sum_eq_single_of_mem (d*e) hm]
    · rw [joint,← mul_div_assoc,mul_sum]
      refine congrArg (fun x : ℝ => x / (d*e:ℕ)) (sum_congr rfl ?_)
      intro r _
      unfold u atom
      split_ifs <;> simp_all only [mul_one,mul_zero,zero_mul,and_self,not_true_eq_false]
    · intro q _ hq
      simp [u,Ne.symm hq]
  simp_rw [he]
  rw [sum_comm,formAt]
  refine sum_congr rfl (fun d hd => ?_)
  rw [sum_comm]
  exact sum_congr rfl (fun e he' => h d e hd he')

def cost (B : Finset ℕ) := 1 + ∑ p ∈ B, 6 / (p:ℝ)

theorem cost_ge (B : Finset ℕ) : 1 ≤ cost B :=
  le_add_of_nonneg_right (sum_nonneg (fun _ _ => by positivity))

theorem energy {N z : ℕ} (he : Even N) (hz : 1 ≤ z) {B : Finset ℕ}
    (hb : B ⊆ z.primesLE) :
    (kernel he hz hb).energy ≤ cost B / total N z := by
  have hm (q : ℕ) :
      mean q (combined N z B q) = ∑ p ∈ insert 1 B, mean q (packet N z p q) := by
    unfold combined mean
    rw [sum_comm,Finset.sum_div]
  change (∑ q ∈ Icc 1 (z^2), mean q (combined N z B q)) ≤ _
  simp_rw [hm]
  have hn : 1 ∉ B := fun h => ((Nat.mem_primesLE.mp (hb h)).2).ne_one rfl
  rw [sum_comm,sum_insert hn,cost,add_div,Finset.sum_div]
  simp_rw [energy_formula]
  exact add_le_add (original_bound he hz)
    (sum_le_sum (fun p hp => MarkedRows.bound he hz (Nat.mem_primesLE.mp (hb hp)).2))

theorem absolute {N z : ℕ} (he : Even N) (hz : 1 ≤ z) (p n : ℕ) :
    |linear N z p n| ≤ (z:ℝ) := by
  unfold linear
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using sum_le_sum (s:=Icc 1 z) (fun d _ => atom_bound he hz p n d)

theorem divisor_bound {N z n : ℕ} (he : Even N) (hz : 1 ≤ z)
    (hn : n ∈ Ioo 0 N) (p : ℕ) :
    |linear N z p n| ≤ tau (n*(N-n)) := by
  obtain ⟨hx,hy⟩ := mem_Ioo.mp hn
  have hn' : n*(N-n) ≠ 0 := (Nat.mul_pos hx (Nat.sub_pos_of_lt hy)).ne'
  have h (d : ℕ) : |atom N z p d n| ≤ if d ∣ n*(N-n) then (1:ℝ) else 0 := by
    by_cases hd : d ∣ n*(N-n)
    · simp only [hd,ite_true]
      exact atom_bound he hz p n d
    · simp [atom_dvd hy.le,hd]
  unfold linear
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun d _ => h d)).trans ?_)
  rw [sum_boole]
  exact Nat.cast_le.mpr (card_le_card (fun _ hd =>
    Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,hn'⟩))

theorem unmarked_zero {N z n p : ℕ} (hn : n ≤ N) (hp : ¬p ∣ n*(N-n)) :
    linear N z p n = 0 := by
  refine sum_eq_zero (fun d _ => ?_)
  by_cases hd : d ∣ n*(N-n)
  · have hh : ¬p ∣ d := fun h => hp (h.trans hd)
    simp [atom_dvd hn,select,hh]
  · simp [atom_dvd hn,hd]

theorem base_eq (N z n : ℕ) (he : Even N) (hz : 1 ≤ z) :
    linear N z 1 n = (coeffs he hz).linear N n := by
  simp [linear,Coeff.linear,atom,Coeff.atom,select,coeffs]

end
end MarkedKernel

/-!
# Logarithmic cost of the extra marked squares in the second moment
-/
namespace MarkedMoment
open Finset Real MarkedKernel DivisorMoments PeriodicSieve
noncomputable section

theorem factor_count {N n : ℕ} (hn : n ∈ Ioo 0 N) :
    (((n*(N-n)).primeFactors).card:ℝ) ≤ 3 * Real.log N := by
  obtain ⟨h₁,h₂⟩ := mem_Ioo.mp hn
  let m := n*(N-n)
  have hm : 0 < m := Nat.mul_pos h₁ (Nat.sub_pos_of_lt h₂)
  have hp : 2 ^ m.primeFactors.card ≤ m := by
    have h := Finset.prod_le_prod (s:=m.primeFactors) (f:=fun _ => (2:ℕ)) (g:=id)
      (fun _ h => (Nat.mem_primeFactors.mp h).1.two_le)
    simpa using h.trans (Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m))
  have ha : m ≤ N^2 := by
    rw [sq]
    exact Nat.mul_le_mul h₂.le (Nat.sub_le _ _)
  have hpow : (2:ℝ) ^ m.primeFactors.card ≤ (N:ℝ)^2 := by exact_mod_cast hp.trans ha
  have ht := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow,Real.log_pow] at ht
  norm_num at ht
  have h2 : (2:ℝ) / 3 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  change (m.primeFactors.card:ℝ) ≤ _
  linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) m.primeFactors.card)]

variable {N z : ℕ} (he : Even N) (hz : 1 ≤ z) {B : Finset ℕ} (hb : B ⊆ z.primesLE)

theorem origin : (kernel he hz hb).weight 0 ≤ (z:ℝ)^3 := by
  change ∑ q ∈ Icc 1 (z^2), combined N z B q 0 ≤ _
  rw [value]
  have h (p : ℕ) : (linear N z p 0)^2 ≤ (z:ℝ)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (absolute he hz p 0) _
  refine (sum_le_sum (fun p _ => h p)).trans ?_
  rw [sum_const,nsmul_eq_mul,pow_succ' (z:ℝ) 2]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (tags hz hb)) (sq_nonneg _)

theorem interior {n : ℕ} (hn : n ∈ Ioo 0 N) (hl : 4 ≤ Real.log N) :
    (kernel he hz hb).weight n ≤ (Real.log N)^2 * (tau (n*(N-n)))^2 := by
  let m := n*(N-n)
  have hm : m ≠ 0 := (Nat.mul_pos (mem_Ioo.mp hn).1 (Nat.sub_pos_of_lt (mem_Ioo.mp hn).2)).ne'
  let S := (insert 1 B).filter (fun p => p ∣ m)
  have hs : S ⊆ insert 1 m.primeFactors := by
    intro p hp
    obtain ⟨h,hd⟩ := mem_filter.mp hp
    rcases mem_insert.mp h with h|h
    · exact mem_insert.mpr (Or.inl h)
    · exact mem_insert_of_mem (Nat.mem_primeFactors.mpr
        ⟨(Nat.mem_primesLE.mp (hb h)).2,hd,hm⟩)
  have hc : (S.card:ℝ) ≤ (Real.log N)^2 := by
    have hh := (card_le_card hs).trans (card_insert_le _ _)
    have h₁ : (S.card:ℝ) ≤ m.primeFactors.card + (1:ℝ) := by exact_mod_cast hh
    have h₂ : (m.primeFactors.card:ℝ) ≤ 3 * Real.log N := factor_count hn
    nlinarith
  have hh : ∑ p ∈ S, (linear N z p n)^2 = ∑ p ∈ insert 1 B, (linear N z p n)^2 := by
    refine sum_subset (filter_subset _ _) (fun p hp hs' => ?_)
    have hd : ¬ p ∣ m := fun h => hs' (mem_filter.mpr ⟨hp,h⟩)
    rw [unmarked_zero (mem_Ioo.mp hn).2.le hd,sq,zero_mul]
  change ∑ q ∈ Icc 1 (z^2), combined N z B q n ≤ _
  rw [value,← hh]
  have h (p : ℕ) : (linear N z p n)^2 ≤ (tau (n*(N-n)))^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (divisor_bound he hz hn p) _
  refine (sum_le_sum (fun p _ => h p)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)

theorem moment (hn : 1 ≤ N) (hq : ((z^2:ℕ):ℝ)^8 ≤ Real.sqrt N)
    (hL : (2:ℝ)^256 ≤ Real.log N) :
    ∑ n ∈ range N, ((kernel he hz hb).weight n)^2 ≤ (N:ℝ)*(Real.log N)^260 := by
  have hl : 4 ≤ Real.log N := le_trans (by norm_num : (4:ℝ) ≤ 2^256) hL
  have hL' : 1 ≤ Real.log N := by linarith only [hl]
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hz' : (1:ℝ) ≤ z := by exact_mod_cast hz
  have heq : range N = insert 0 (Ioo 0 N) := by
    ext n
    simp only [mem_range,mem_insert,mem_Ioo]
    omega
  have h₀ : ((kernel he hz hb).weight 0)^2 ≤ (N:ℝ) := by
    refine (pow_le_pow_left₀ ((kernel he hz hb).positive _) (origin he hz hb) 2).trans ?_
    rw [Nat.cast_pow,← pow_mul] at hq
    rw [← pow_mul]
    exact (pow_le_pow_right₀ hz' (by decide : 3*2 ≤ 2*8)).trans (hq.trans
      (Real.sqrt_le_iff.mpr ⟨by positivity,le_self_pow₀ hn' (by decide)⟩))
  have h₁ : (1:ℝ) ≤ (1+Real.log N)^255 := one_le_pow₀ (by linarith only [hL'])
  have h₂ := pow_le_pow_left₀ (by linarith only [hL'] : 0 ≤ 1+Real.log N)
    (by linarith only [hL'] : 1+Real.log N ≤ 2*Real.log N) 255
  have h₃ : 2*(1+Real.log N)^255 ≤ (Real.log N)^256 := by
    refine (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [mul_pow,← mul_assoc,← pow_succ',pow_succ' (Real.log N) 255]
    exact mul_le_mul_of_nonneg_right hL (pow_nonneg (zero_le_one.trans hL') _)
  have h₄ (n : ℕ) (hn' : n ∈ Ioo 0 N) :
      ((kernel he hz hb).weight n)^2 ≤ (Real.log N)^4 * tau (n*(N-n))^4 := by
    exact (pow_le_pow_left₀ ((kernel he hz hb).positive _) (interior he hz hb hn' hl) 2).trans_eq
      (by ring)
  rw [heq,sum_insert (by simp)]
  let R := (N:ℝ)*(1+Real.log N)^255
  have h₅ : (N:ℝ) ≤ (Real.log N)^4 * R :=
    (le_mul_of_one_le_right (Nat.cast_nonneg _) h₁).trans
      (le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans h₁)) (one_le_pow₀ hL'))
  refine (add_le_add (h₀.trans h₅) (sum_le_sum h₄)).trans ?_
  rw [← mul_sum,← mul_add]
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl (reflected_moment N hn))
    (by positivity : 0 ≤ (Real.log N)^4)).trans ?_
  unfold R
  rw [← mul_add,← two_mul,show 260 = 4+256 by rfl,pow_add,mul_left_comm (N:ℝ) ((Real.log N)^4)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg _))
    (by positivity)

end
end MarkedMoment

/-!
# Transfer with a variable energy bound, retaining the target's local factor
-/
namespace MarkedUniform
open Finset Real Filter SemiprimeReduction SwapAveraging CharacterTransfer
  PeriodicSieve PairedBound PairedAsymptotic ExplicitCertificates
  MarkedKernel SieveFamily
noncomputable section

theorem marked_tail {C : ℝ} {N : ℕ} (hC : 0 ≤ C)
    (hl : 1 ≤ Real.log N) (hn : (1:ℝ) ≤ N) {S : ℝ}
    (hS : S ≤ (N:ℝ)*(Real.log N)^260) :
    Real.sqrt (lower (C+264) N * (tolerance C N + 1) * S) ≤
       2*(N:ℝ) / (Real.log N)^4 := by
  have hp : 0 < Real.log N := by linarith
  have hbase := (price hC hl hn).2
  have hshift : lower (C+264) N = lower C N / (Real.log N)^264 := by
    unfold lower smoothScale
    rw [Real.rpow_add hp]
    norm_num
    ring
  rw [hshift]
  refine (Real.sqrt_le_iff).mpr ⟨by positivity,?_⟩
  have h₀ : 0 ≤ lower C N := by unfold lower smoothScale; positivity
  have h1 : 0 ≤ tolerance C N := by unfold tolerance; positivity
  calc
    _ ≤ lower C N / (Real.log N)^264 * (tolerance C N + 1) *
       ((N:ℝ)*(Real.log N)^260) := mul_le_mul_of_nonneg_left hS (by positivity)
    _ = (lower C N * (tolerance C N + 1)) * (N/(Real.log N)^4) := by field_simp
    _ ≤ (2*(N:ℝ) / (Real.log N)^4) * (N/(Real.log N)^4) :=
      mul_le_mul_of_nonneg_right hbase (by positivity)
    _ ≤ _ := by
      rw [sq]
      gcongr
      linarith [Nat.cast_nonneg (α:=ℝ) N]

theorem transfer {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ M : ℝ, 0 < M → ∀ (Q : ℕ) (k : Kernel Q),
      (Q:ℝ)^8 ≤ Real.sqrt N →
      k.energy ≤ M * Real.log (Real.log N) / (Real.log N)^2 →
      ∑ n ∈ range N, (k.weight n)^2 ≤ (N:ℝ)*(Real.log N)^260 →
      (Q:ℝ) ≤ lower (C+264) N ∧
      ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
        2*(Q:ℝ) + (∑ d ∈ D, k.weight d) ≤ (10+6*M*(2*(C+264)+12))*scale N := by
  let U := C + 264
  have hU : 0 ≤ U := by unfold U; linarith
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨K,hK,hband⟩ := PrimeBand.weight_bounds
  filter_upwards [scale_bound U,CapacityUpper.lower_wide U,
    (CapacityUpper.lower_grows U).eventually (eventually_ge_atTop K),
    hg.eventually (eventually_ge_atTop 1),
    (Real.tendsto_log_atTop.comp hg).eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 1,absorb] with N hb hwide hy hl hll hn hab
  intro M hM Q k hQ hE hS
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
  have htail := marked_tail hC hl hN.le hS
  have ho := overhead hC (show C ≤ U by unfold U; linarith) hl hN.le hcut
  have hmain := main_cost hM.le hl hll hweight
  have hab' : 2*(N:ℝ)/(Real.log N)^4 ≤ 2*scale N := hab.trans_eq (by unfold scale; ring)
  change Real.sqrt (lower U N * (tolerance C N + 1) * _) ≤ _ at htail
  rw [show 8*(N:ℝ)/(Real.log N)^4 = 4 * (2*(N:ℝ)/(Real.log N)^4) by ring] at ho
  change _ ≤ (10+6*M*(2*U+12))*scale N
  linarith only [hfin,htail,ho,hmain,hab']

def levelZ (N : ℕ) := cutoff N ^ 16

theorem mass :
    ∀ᶠ N : ℕ in atTop, 1 ≤ levelZ N ∧ (Even N →
      (Real.log N)^2 ≤ 2097152 * EulerBounds.E N.primeFactors * total N (levelZ N)) := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hx : Tendsto (fun N : ℕ => Real.exp (Real.log N / 512)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (hl.atTop_div_const (by norm_num : (0:ℝ) < 512))
  have ht : Tendsto cutoff atTop atTop := tendsto_nat_floor_atTop.comp hx
  have hw := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp ht
  filter_upwards [eventually_ge_atTop 1,hl.eventually (eventually_ge_atTop 1024),
    hx.eventually (eventually_ge_atTop 2),ht.eventually (eventually_gt_atTop 1),
    hw.eventually FactorLoss.logsum_le] with N hn hL hX ht' hs
  refine ⟨one_le_pow₀ ht'.le,?_⟩
  intro he
  change 1024 ≤ Real.log N at hL
  change FactorLoss.W (PrimeBand.primes (cutoff N)) ≤ 3 * Real.log (cutoff N) at hs
  rw [PrimeBand.primes,Nat.floor_natCast] at hs
  have h₁ := (PrimeBand.log_floor hX).1
  rw [Real.log_exp] at h₁
  change Real.log N / 512 - 1 ≤ Real.log (cutoff N) at h₁
  have h₂ : Real.log N ≤ 1024 * Real.log (cutoff N) := by linarith
  have ha := pow_le_pow_left₀ (Real.log_natCast_nonneg _) (EulerBounds.lower ht'.le) 2
  have hb := (ha.trans (SieveMass.compare_prod he hn)).trans
    (mul_le_mul_of_nonneg_right (SieveMass.truncated he ht' hs)
      (zero_le_one.trans (UniformPairs.factor_one N)))
  unfold levelZ
  linarith [pow_le_pow_left₀ (Real.log_natCast_nonneg _) h₂ 2]

def loss (N : ℕ) (B : Finset ℕ) :=
  cost B * EulerBounds.E N.primeFactors / Real.log (Real.log N)

def constant (C : ℝ) := 10 + 6*2097152*(2*(C+264)+12)

theorem constant_pos {C : ℝ} (hC : 0 ≤ C) : 0 < constant C := by
  unfold constant
  positivity

theorem scale_nonneg (N : ℕ) : 0 ≤ scale N := by
  have := Real.log_natCast_nonneg N
  unfold scale
  positivity

theorem uniform {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∃ hz : 1 ≤ levelZ N, ∀ (he : Even N)
      (B : Finset ℕ) (hb : B ⊆ (levelZ N).primesLE) (D A : Finset ℕ),
      Shape N D A → Tests C N D A →
        2*((levelZ N ^ 2:ℕ):ℝ) + (∑ d ∈ D, (kernel he hz hb).weight d) ≤
          constant C * (1 + loss N B) * scale N := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [transfer hC,mass,eventually_ge_atTop 1,
    hg.eventually (eventually_ge_atTop ((2:ℝ)^256)),
    (Real.tendsto_log_atTop.comp hg).eventually (eventually_gt_atTop 0)]
    with N h hm hn hL hll
  refine ⟨hm.1,?_⟩
  intro he B hb D A hs ht
  change (2:ℝ)^256 ≤ Real.log N at hL
  change 0 < Real.log (Real.log N) at hll
  have hl : 0 < Real.log N := lt_of_lt_of_le (by positivity) hL
  have hp := total_pos he hm.1
  have hcost := cost_ge B
  have hfac := UniformPairs.factor_one N
  have hr : 0 < loss N B := by
    unfold loss
    have h₁ := zero_lt_one.trans_le hcost
    have h₂ := zero_lt_one.trans_le hfac
    positivity
  have henergy : (kernel he hm.1 hb).energy ≤
      (2097152 * loss N B) * Real.log (Real.log N) / (Real.log N)^2 := by
    apply (energy he hm.1 hb).trans
    rw [loss,mul_assoc (2097152:ℝ),div_mul_cancel₀ _ hll.ne',
      div_le_div_iff₀ hp (sq_pos_of_pos hl)]
    linarith only [mul_le_mul_of_nonneg_left (hm.2 he) (zero_le_one.trans hcost)]
  have hq := ExplicitCertificates.level hn
  have hmoment := MarkedMoment.moment he hm.1 hb hn hq hL
  refine ((h _ (by positivity) _ _ hq henergy hmoment).2 D A hs ht).trans ?_
  apply mul_le_mul_of_nonneg_right _ (scale_nonneg N)
  unfold constant
  linarith

end
end MarkedUniform

/-!
# Deletions whose complement has at most one distinct small prime factor
-/
namespace OneSmall
open Finset Real Filter MarkedKernel MarkedRows MarkedUniform CharacterTransfer
  SwapAveraging PairedAsymptotic
noncomputable section
open scoped Classical

def single (z : ℕ) (B : Finset ℕ) (m : ℕ) : Prop :=
  ∃ p ∈ insert 1 B, ∀ q ∈ z.primesLE, q ∣ m → q = p

def covered (z N : ℕ) (B D : Finset ℕ) :=
  D.filter (fun d => N-d ≤ z^2 ∨ single z B (N-d))

theorem small_dvd {z n N p : ℕ} (hp : ∀ q ∈ z.primesLE, q ∣ N-n → q = p)
    (hn : n.Prime) (hl : z < n) {d : ℕ} (hd : d ∈ Icc 1 z) (hd' : d ≠ 1)
    (h : d ∣ n*(N-n)) : p ∣ d ∧ p ≠ 1 := by
  have hq := Nat.minFac_prime hd'
  have hd₁ := (mem_Icc.mp hd).1
  have hd₂ := (Nat.minFac_le hd₁).trans (mem_Icc.mp hd).2
  have hq' := Nat.minFac_dvd d
  have hnd : ¬ d.minFac ∣ n := by
    intro hx
    exact (hd₂.trans_lt hl).ne ((hn.eq_one_or_self_of_dvd _ hx).resolve_left hq.ne_one)
  have ha := (hq.dvd_mul.mp (hq'.trans h)).resolve_left hnd
  rw [← hp _ (Nat.mem_primesLE.mpr ⟨hd₂,hq⟩) ha]
  exact ⟨hq',hq.ne_one⟩

theorem difference {N z n p : ℕ} (he : Even N) (hz : 1 ≤ z)
    (hn : n.Prime) (hl : z < n) (hlt : n < N)
    (hp : ∀ q ∈ z.primesLE, q ∣ N-n → q = p) :
    linear N z 1 n - (if p = 1 then 0 else linear N z p n) = 1 := by
  unfold linear
  have hzero : (if p = 1 then 0 else ∑ d ∈ Icc 1 z, atom N z p d n) =
      ∑ d ∈ Icc 1 z, if p = 1 then 0 else atom N z p d n := by
    by_cases h : p = 1 <;> simp [h]
  rw [hzero,← sum_sub_distrib,sum_eq_single_of_mem 1 (mem_Icc.mpr ⟨le_rfl,hz⟩)]
  · by_cases h : p = 1
    · simp [atom_dvd hlt.le,select,h,SieveDiagonal.unit he hz]
    · have hd : ¬p ∣ 1 := mt Nat.dvd_one.mp h
      simp [atom_dvd hlt.le,select,h,hd,SieveDiagonal.unit he hz]
  · intro d hd hd'
    by_cases h : d ∣ n*(N-n)
    · obtain ⟨hpd,hp'⟩ := small_dvd hp hn hl hd hd' h
      simp [atom_dvd hlt.le,h,select,hpd,hp']
    · simp [atom_dvd hlt.le,h]

theorem majorizes {N z n : ℕ} (he : Even N) (hz : 1 ≤ z)
    {B : Finset ℕ} (hb : B ⊆ z.primesLE) (hn : n.Prime) (hl : z < n) (hlt : n < N)
    (hs : single z B (N-n)) :
    1 ≤ 2 * (kernel he hz hb).weight n := by
  obtain ⟨p,hp,ha⟩ := hs
  have h := difference he hz hn hl hlt ha
  change 1 ≤ 2 * ∑ q ∈ Icc 1 (z^2), combined N z B q n
  rw [MarkedKernel.value]
  by_cases h₁ : p = 1
  · simp only [h₁,ite_true,sub_zero] at h
    have hs' := single_le_sum (f:=fun j => (linear N z j n)^2)
      (fun j _ => sq_nonneg _) (mem_insert_self 1 B)
    rw [h] at hs'
    linarith
  · simp only [h₁,ite_false] at h
    have ht : ({1,p} : Finset ℕ) ⊆ insert 1 B :=
      insert_subset_iff.mpr ⟨mem_insert_self _ _,singleton_subset_iff.mpr hp⟩
    have hh := sum_le_sum_of_subset_of_nonneg (f:=fun j => (linear N z j n)^2)
      ht (fun j _ _ => sq_nonneg _)
    rw [sum_insert (by simpa using Ne.symm h₁),sum_singleton] at hh
    nlinarith [sq_nonneg (linear N z 1 n + linear N z p n),congrArg (fun x : ℝ => x^2) h]

theorem charge {N z : ℕ} (he : Even N) (hz : 1 ≤ z)
    {B D A : Finset ℕ} (hb : B ⊆ z.primesLE) (hs : Shape N D A) :
    ((covered z N B D).card:ℝ) ≤
      2 * (2*((z^2:ℕ):ℝ) + ∑ d ∈ D, (kernel he hz hb).weight d) := by
  let Q := z^2
  let k := kernel he hz hb
  let G := D.filter (fun n => 1 ≤ 2 * k.weight n)
  let S := Icc 1 Q
  have hu : covered z N B D ⊆ (S ∪ S.image (fun d => N-d)) ∪ G := by
    intro d hd
    obtain ⟨hm,ha⟩ := mem_filter.mp hd
    obtain ⟨hp,hn⟩ := hs.1 d hm
    by_cases h₁ : d ≤ Q
    · exact mem_union_left _ (mem_union_left _ (mem_Icc.mpr ⟨hp.pos,h₁⟩))
    by_cases h₂ : N-d ≤ Q
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨N-d,mem_Icc.mpr ⟨by omega,h₂⟩,by omega⟩))
    have hl := (le_self_pow₀ hz (by decide : 2 ≠ 0)).trans_lt (not_le.mp h₁)
    exact mem_union_right _ (mem_filter.mpr ⟨hm,
      majorizes he hz hb hp hl hn (ha.resolve_left h₂)⟩)
  have hc : (covered z N B D).card ≤ 2*Q+G.card := by
    refine (card_le_card hu).trans ((card_union_le _ _).trans (Nat.add_le_add_right ?_ _))
    refine (card_union_le _ _).trans ((Nat.add_le_add_left card_image_le _).trans ?_)
    simp [S,two_mul]
  have hg : (G.card:ℝ) ≤ 2 * ∑ n ∈ D, k.weight n := by
    have hh : (∑ _n ∈ G, (1:ℝ)) ≤ ∑ n ∈ G, 2*k.weight n :=
      sum_le_sum (fun n hn => (mem_filter.mp hn).2)
    rw [mul_sum]
    have hsub : G ⊆ D := filter_subset _ _
    simpa using hh.trans (sum_le_sum_of_subset_of_nonneg hsub
      (fun n _ _ => mul_nonneg (by norm_num) (k.positive n)))
  have hc' : ((covered z N B D).card:ℝ) ≤ 2 * (Q:ℝ) + G.card := by exact_mod_cast hc
  change _ ≤ 2*(2*(Q:ℝ) + ∑ n ∈ D, k.weight n)
  linarith [Nat.cast_nonneg (α:=ℝ) Q]

def part (N : ℕ) (B D : Finset ℕ) := covered (levelZ N) N B D
def allSmall (N : ℕ) := (levelZ N).primesLE
def full (N : ℕ) (D : Finset ℕ) := part N (allSmall N) D

theorem estimate {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ B ⊆ allSmall N, ∀ D A : Finset ℕ,
      Shape N D A → Tests C N D A →
        ((part N B D).card:ℝ) ≤ 2 * constant C * (1 + loss N B) * scale N := by
  filter_upwards [MarkedUniform.uniform hC] with N h
  intro he B hb D A hs ht
  obtain ⟨hz,hu⟩ := h
  exact (charge he hz hb hs).trans
    ((mul_le_mul_of_nonneg_left (hu he B hb D A hs ht) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
      (by ring))

theorem semiprime {m z : ℕ} (h : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a*b=m) :
    m ≤ z^2 ∨ single z z.primesLE m := by
  obtain ⟨a,b,ha,hb,rfl⟩ := h
  by_cases h₁ : a ≤ z
  · by_cases h₂ : b ≤ z
    · exact Or.inl ((Nat.mul_le_mul h₁ h₂).trans_eq (sq z).symm)
    · refine Or.inr ⟨a,mem_insert_of_mem (Nat.mem_primesLE.mpr ⟨h₁,ha⟩),?_⟩
      intro p hp hd
      obtain ⟨hle,hp'⟩ := Nat.mem_primesLE.mp hp
      have hh : ¬p ∣ b := fun hg => h₂
        (((hb.eq_one_or_self_of_dvd _ hg).resolve_left hp'.ne_one) ▸ hle)
      exact (ha.eq_one_or_self_of_dvd _ ((hp'.dvd_mul.mp hd).resolve_right hh)).resolve_left hp'.ne_one
  · have hnd (p : ℕ) (hp : p ∈ z.primesLE) (hd : p ∣ a*b) : p = b := by
      obtain ⟨hle,hp'⟩ := Nat.mem_primesLE.mp hp
      have hh : ¬p ∣ a := fun hg => h₁
        (((ha.eq_one_or_self_of_dvd _ hg).resolve_left hp'.ne_one) ▸ hle)
      exact (hb.eq_one_or_self_of_dvd _ ((hp'.dvd_mul.mp hd).resolve_left hh)).resolve_left hp'.ne_one
    by_cases h₂ : b ≤ z
    · exact Or.inr ⟨b,mem_insert_of_mem (Nat.mem_primesLE.mpr ⟨h₂,hb⟩),hnd⟩
    · refine Or.inr ⟨1,mem_insert_self _ _,?_⟩
      intro p hp hd
      exact (h₂ ((hnd p hp hd) ▸ (Nat.mem_primesLE.mp hp).1)).elim

end
end OneSmall

/-!
# Reciprocal prime costs and the local factor
-/
namespace MarkedCost
open Finset Filter Real PrimeFamilies TruncatedProducts EulerBounds
  PairedAsymptotic MarkedKernel MarkedUniform OneSmall
noncomputable section

theorem prime_cost_bound {p : ℕ} (hp : p.Prime) :
    6 / (p:ℝ) ≤ 12 * Real.log (1 + recip p) := by
  have h : 1 ≤ (p:ℝ) := by exact_mod_cast hp.pos
  have ha : 0 ≤ recip p := by unfold recip; positivity
  have hb : recip p ≤ 1 := inv_le_one_of_one_le₀ h
  have hc := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < 1 + recip p)
  have hd : recip p / 2 ≤ 1 - (1 + recip p)⁻¹ := by
    field_simp
    nlinarith
  rw [div_eq_mul_inv]
  change 6 * recip p ≤ _
  linarith

theorem harmonic_product {x : ℕ} (hx : 1 < x)
    (hW : FactorLoss.W x.primesLE ≤ 3 * Real.log x) :
    H recip x.primesLE ≤ 2 * (1 + 8 * Real.log x) := by
  have hg : good x.primesLE := fun p hp => (Nat.mem_primesLE.mp hp).2
  have hx' : (1:ℝ) < x := by exact_mod_cast hx
  have hY : (1:ℝ) < (x:ℝ)^8 := one_lt_pow₀ hx' (by decide)
  let r := fun p => recip p / (1 + recip p)
  have ht' : 2 * (∑ p ∈ x.primesLE, Real.log p * r p) ≤ Real.log ((x:ℝ)^8) := by
    have ha : (∑ p ∈ x.primesLE, Real.log p * r p) ≤ FactorLoss.W x.primesLE := by
      refine sum_le_sum (fun p _ => ?_)
      rw [div_eq_mul_inv]
      have hr : 0 ≤ recip p := by unfold recip; positivity
      exact mul_le_mul_of_nonneg_left (div_le_self hr (le_add_of_nonneg_right hr))
        (Real.log_natCast_nonneg p)
    rw [Real.log_pow]
    norm_num
    linarith [Real.log_natCast_nonneg x]
  have hc := cut hg recip r (fun p _ => by unfold recip; positivity)
    (fun p _ => (div_mul_cancel₀ (recip p) (show 1 + recip p ≠ 0 by unfold recip; positivity)).symm)
    hY ht'
  have hp := part_le hg hY.le
  rw [Real.log_pow] at hp
  norm_num at hp
  linarith

theorem cost_bound : ∀ᶠ N : ℕ in atTop, cost (allSmall N) ≤ 217 * Real.log (Real.log N) := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_gt_atTop 1,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually FactorLoss.logsum_le,
    hg.eventually (eventually_ge_atTop 1),
    (Real.tendsto_log_atTop.comp hg).eventually (eventually_ge_atTop 1)]
    with N hn hw hl hell
  change FactorLoss.W (PrimeBand.primes N) ≤ 3 * Real.log N at hw
  rw [PrimeBand.primes,Nat.floor_natCast] at hw
  change 1 ≤ Real.log N at hl
  change 1 ≤ Real.log (Real.log N) at hell
  have hs : allSmall N ⊆ N.primesLE := by
    have hq : ((levelZ N ^ 2:ℕ):ℝ)^8 ≤ Real.sqrt N := ExplicitCertificates.level hn.le
    have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn.le
    have hz : levelZ N ≤ N := by
      by_cases h : 1 ≤ levelZ N
      · have h' : (1:ℝ) ≤ levelZ N := by exact_mod_cast h
        rw [Nat.cast_pow,← pow_mul] at hq
        have hle := (le_self_pow₀ h' (by decide : 2*8 ≠ 0)).trans hq
        exact_mod_cast hle.trans (Real.sqrt_le_iff.mpr ⟨by positivity,le_self_pow₀ hn' (by decide)⟩)
      · omega
    intro p hp
    obtain ⟨h₁,h₂⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨h₁.trans hz,h₂⟩
  have hh : (∑ p ∈ allSmall N, 6 / (p:ℝ)) ≤ 12 * Real.log (H recip N.primesLE) := by
    have hpos (p : ℕ) (_ : p ∈ N.primesLE) : 0 < 1 + recip p := by unfold recip; positivity
    rw [H,Real.log_prod (fun p hp => (hpos p hp).ne'),mul_sum]
    exact (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => by positivity)).trans
      (sum_le_sum (fun p hp => prime_cost_bound (Nat.mem_primesLE.mp hp).2))
  have hpos : 0 < H recip N.primesLE := prod_pos (fun p _ => by unfold recip; positivity)
  have hl' : 0 < Real.log N := by linarith
  have hu := Real.log_le_log hpos
    (show H recip N.primesLE ≤ 18 * Real.log N by linarith [harmonic_product hn hw])
  rw [Real.log_mul (by norm_num) hl'.ne'] at hu
  unfold cost
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 18)]

theorem local_bound :
    ∀ᶠ N : ℕ in atTop, 1 + loss N (allSmall N) ≤ 218 * E N.primeFactors := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [cost_bound,(Real.tendsto_log_atTop.comp hg).eventually
    (eventually_gt_atTop 0)] with N hc hl
  change 0 < Real.log (Real.log N) at hl
  have hf := UniformPairs.factor_one N
  have ha := mul_le_mul_of_nonneg_right hc (zero_le_one.trans hf)
  rw [loss,← le_sub_iff_add_le',div_le_iff₀ hl]
  linarith [mul_le_mul_of_nonneg_right hf hl.le]

theorem bounded_cost {K : ℝ} (hk : 1 ≤ K) :
    ∀ᶠ N : ℕ in atTop, ∀ B : Finset ℕ, cost B ≤ K → 1 + loss N B ≤ 37*K := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [FactorLoss.upper,(Real.tendsto_log_atTop.comp hg).eventually
    (eventually_gt_atTop 0)] with N hf hl
  change 0 < Real.log (Real.log N) at hl
  intro B hb
  have h := mul_le_mul hb hf (zero_le_one.trans (UniformPairs.factor_one _)) (zero_le_one.trans hk)
  rw [loss,← le_sub_iff_add_le',div_le_iff₀ hl]
  linarith [mul_le_mul_of_nonneg_right hk hl.le]

end
end MarkedCost

/-!
# A pointwise local factor, a mean bound and an exponential tail over targets
-/
namespace LocalCapacity
open Finset Real Filter PairedAsymptotic CharacterTransfer SwapAveraging
  OneSmall MarkedCost MarkedUniform MarkedKernel
open scoped Classical
noncomputable section

def factor (N : ℕ) := EulerBounds.E N.primeFactors
def bound (C : ℝ) := 436 * constant C

theorem positive {C : ℝ} (hC : 0 ≤ C) : 0 < bound C :=
  mul_pos (by norm_num) (constant_pos hC)

theorem pointwise {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ((full N D).card:ℝ) ≤ bound C * factor N * scale N := by
  filter_upwards [estimate hC,local_bound] with N h hN
  intro he D A hs ht
  refine (h he _ (Subset.refl _) D A hs ht).trans ?_
  apply mul_le_mul_of_nonneg_right _ (scale_nonneg N)
  unfold bound factor
  exact (mul_le_mul_of_nonneg_left hN
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (constant_pos hC).le)).trans_eq (by ring)

theorem sharp_selection {C K : ℝ} (hC : 0 ≤ C) (hk : 1 ≤ K) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ B ⊆ allSmall N, cost B ≤ K →
      ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ((part N B D).card:ℝ) ≤ bound C * K * scale N := by
  filter_upwards [estimate hC,bounded_cost hk] with N h hN
  intro he B hb ha D A hs ht
  refine (h he B hb D A hs ht).trans ?_
  apply mul_le_mul_of_nonneg_right _ (scale_nonneg N)
  have hpos := constant_pos hC
  refine (mul_le_mul_of_nonneg_left (hN B ha) (by positivity : 0 ≤ 2 * constant C)).trans ?_
  unfold bound
  linarith [mul_pos hpos (zero_lt_one.trans_le hk)]

def two (N : ℕ) (D : Finset ℕ) :=
  D.filter (fun d => ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a*b = N-d)

theorem two_subset (N : ℕ) (D : Finset ℕ) : two N D ⊆ full N D := by
  intro d hd
  obtain ⟨hm,h⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨hm,semiprime h⟩

theorem semiprime_estimate {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ((two N D).card:ℝ) ≤ bound C * factor N * scale N := by
  filter_upwards [pointwise hC] with N h
  intro he D A hs ht
  exact (Nat.cast_le.mpr (card_le_card (two_subset _ _))).trans (h he D A hs ht)

theorem mean_factor {Y : ℕ} (hy : 1 ≤ Y) :
    ∑ N ∈ Icc 1 Y, factor N ≤ 6 * (Y:ℝ) := by
  have h := MeanFactor.sparse (S:=Icc 1 Y) (Subset.refl _) hy (le_refl 1)
  simp [factor] at h ⊢
  linarith

theorem mean_capacity {C : ℝ} (hC : 0 ≤ C) :
    ∃ n₀ : ℕ, ∀ Y : ℕ, 1 ≤ Y → ∀ S ⊆ Icc 1 Y, ∀ D A : ℕ → Finset ℕ,
      (∀ N ∈ S, n₀ ≤ N ∧ Even N ∧ Shape N (D N) (A N) ∧ Tests C N (D N) (A N)) →
      ∑ N ∈ S, ((full N (D N)).card:ℝ) / scale N ≤ 6 * bound C * Y := by
  obtain ⟨n₀,h₀⟩ := eventually_atTop.mp (pointwise hC)
  refine ⟨n₀,?_⟩
  intro Y hy S hS D A h
  have ha (N : ℕ) (hn : N ∈ S) :
      ((full N (D N)).card:ℝ) / scale N ≤ bound C * factor N := by
    obtain ⟨hle,he,hs,ht⟩ := h N hn
    rcases (scale_nonneg N).eq_or_lt with hz|hp
    · rw [← hz,div_zero]
      exact mul_nonneg (positive hC).le (zero_le_one.trans (UniformPairs.factor_one N))
    · exact (div_le_iff₀ hp).mpr (h₀ N hle he _ _ hs ht)
  refine (sum_le_sum ha).trans ?_
  rw [← mul_sum]
  have hfac := (sum_le_sum_of_subset_of_nonneg hS
    (f:=factor) (fun N _ _ => zero_le_one.trans (UniformPairs.factor_one N))).trans (mean_factor hy)
  exact (mul_le_mul_of_nonneg_left hfac (positive hC).le).trans_eq (by ring)

def exceptional (C : ℝ) (n₀ Y T : ℕ) :=
  (Icc 1 Y).filter (fun N => n₀ ≤ N ∧ Even N ∧ ∃ D A : Finset ℕ,
    Shape N D A ∧ Tests C N D A ∧
    bound C * (3 + 2 * Real.log T) * scale N < ((full N D).card:ℝ))

theorem sparse_tail {C : ℝ} (hC : 0 ≤ C) :
    ∃ n₀ : ℕ, ∀ Y T : ℕ, 1 ≤ Y → 1 ≤ T →
      ((exceptional C n₀ Y T).card:ℝ) ≤ 4 * Y / T := by
  obtain ⟨n₀,h₀⟩ := eventually_atTop.mp (pointwise hC)
  refine ⟨n₀,?_⟩
  intro Y T hy ht
  let S := exceptional C n₀ Y T
  have hsub : S ⊆ Icc 1 Y := filter_subset _ _
  have hb := MeanFactor.sparse hsub hy ht
  have hh (N : ℕ) (hn : N ∈ S) : 3 + 2 * Real.log T ≤ EulerBounds.E N.primeFactors := by
    obtain ⟨_,hle,he,D,A,hs,hχ,hg⟩ := mem_filter.mp hn
    have hh := hg.trans_le (h₀ N hle he D A hs hχ)
    by_contra! h
    exact (not_le.mpr hh) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h.le (positive hC).le) (scale_nonneg N))
  have hs := (sum_le_sum hh).trans hb
  rw [sum_const,nsmul_eq_mul] at hs
  change (S.card:ℝ) ≤ _
  linarith

end
end LocalCapacity

/-!
# Joint control of the reflected divisor classes up to the character cutoff
-/
namespace ReflectedCounts
open Finset Filter Real SemiprimeReduction CharacterTransfer DivisorMoments
  SwapAveraging PairedAsymptotic
noncomputable section
open scoped Classical

def atMod (N m : ℕ) (S : Finset ℕ) := fiber m (N % m) S
def size (N m : ℕ) (S : Finset ℕ) : ℝ := (atMod N m S).card
def strip (C : ℝ) (N : ℕ) (A : Finset ℕ) := core (C+260) N A
def limit (C : ℝ) (N : ℕ) := ⌊lower C N⌋₊
def error (C : ℝ) (N : ℕ) (D A : Finset ℕ) (m : ℕ) :=
  |size N m D - size N m (strip C N A)|

theorem mem_at {m n N : ℕ} {S : Finset ℕ} (hn : n ≤ N) :
    n ∈ atMod N m S ↔ n ∈ S ∧ m ∣ N-n := by
  rw [atMod,fiber,mem_filter,← Nat.modEq_iff_dvd' hn]
  rfl

theorem divisor_sum {N : ℕ} (Q : ℕ) {V : Finset ℕ} (hv : ∀ a ∈ V, a < N) :
    ∑ m ∈ Icc 1 Q, size N m V ≤ ∑ a ∈ V, tau (N-a) := by
  have hh (m : ℕ) : size N m V =
      ∑ a ∈ V, if a % m = N % m then (1:ℝ) else 0 := by
    rw [sum_boole]
    rfl
  simp_rw [hh]
  rw [sum_comm]
  refine sum_le_sum (fun a ha => ?_)
  rw [sum_boole,tau]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro d hd
  have h := hv a ha
  have hmod : a ≡ N [MOD d] := (mem_filter.mp hd).2
  exact Nat.mem_divisors.mpr ⟨(Nat.modEq_iff_dvd' h.le).mp hmod,(Nat.sub_pos_of_lt h).ne'⟩

theorem divisor_moment {N : ℕ} (hn : 1 ≤ N) (hl : 2 ≤ Real.log N)
    {V : Finset ℕ} (hv : ∀ a ∈ V, a < N) :
    ∑ a ∈ V, (tau (N-a))^2 ≤ (N:ℝ) * (Real.log N)^256 := by
  have hi : ∑ a ∈ V, (tau (N-a))^2 ≤ ∑ i ∈ Icc 1 N, (tau i)^2 := by
    refine sum_le_sum_of_injOn (fun a => N-a) ?_ ?_ (fun _ _ => le_rfl)
      (fun _ _ _ => sq_nonneg _)
    · intro a ha b hb he
      have ha' := hv a ha
      have hb' := hv b hb
      change N-a = N-b at he
      omega
    · exact image_subset_iff.mpr (fun a ha => mem_Icc.mpr ⟨Nat.sub_pos_of_lt (hv a ha),
        Nat.sub_le _ _⟩)
  apply (hi.trans (moment_bound 2 N hn)).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have h₁ : 1 + Real.log N ≤ (Real.log N)^2 := by nlinarith
  refine (pow_le_pow_left₀ (by linarith : 0 ≤ 1 + Real.log N) h₁ _).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by linarith) (by decide)

theorem total_error {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∑ m ∈ Icc 1 (limit C N), error C N D A m ≤ 4 * N / (Real.log N)^4 := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [scale_bound (C+260),eventually_ge_atTop 1,
    hg.eventually (eventually_ge_atTop 2)] with N hb hn hl
  intro D A hs ht
  change 2 ≤ Real.log N at hl
  have hlog : 1 ≤ Real.log N := by linarith
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hl' : 0 < Real.log N := by linarith
  have hy : 0 ≤ lower C N := by unfold lower smoothScale; positivity
  obtain ⟨h₁,h₂⟩ := price hC hlog hn'
  have hlim : (limit C N:ℝ) ≤ lower C N := Nat.floor_le hy
  let V := A \ strip C N A
  have hv (a : ℕ) (ha : a ∈ V) : a < N := (hs.2.1 a (mem_sdiff.mp ha).1).2.1
  have he (m : ℕ) (hm : m ∈ Icc 1 (limit C N)) :
      error C N D A m ≤ (tolerance C N + 1) + size N m V := by
    obtain ⟨hm₁,hm₂⟩ := mem_Icc.mp hm
    have hm' := (Nat.cast_le (α:=ℝ) |>.mpr hm₂).trans (hlim.trans h₁)
    have hd := discrepancy hs ht hm₁ hm' (Nat.mod_lt N hm₁)
    have hsub : atMod N m (strip C N A) ⊆ atMod N m A := by
      intro a ha
      obtain ⟨ha',ha''⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨(mem_core.mp ha').1,ha''⟩
    have hV : atMod N m V = atMod N m A \ atMod N m (strip C N A) := by
      ext x
      simp only [V,atMod,fiber,mem_filter,Finset.mem_sdiff]
      tauto
    have hid : size N m V + size N m (strip C N A) = size N m A := by
      unfold size
      rw [hV,← Nat.cast_add,card_sdiff_add_card_eq_card hsub]
    have hv' : 0 ≤ size N m V := Nat.cast_nonneg _
    change |size N m D - size N m A| ≤ _ at hd
    unfold error
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hd).1],by linarith [(abs_le.mp hd).2]⟩
  have h₃ := (price (show 0 ≤ C + 260 by linarith) hlog hn').1
  have hsize : (V.card:ℝ) ≤ lower (C+260) N * (tolerance C N + 1) :=
    WeightedCore.outside hs ht h₃ hlog hb
  have hout : (∑ a ∈ V, tau (N-a)) ≤ 2 * N / (Real.log N)^4 := by
    apply le_trans _ (tail_cost hC hlog hn' (divisor_moment hn hl hv))
    have hh := sum_mul_sq_le_sq_mul_sq V (fun _ => (1:ℝ)) (fun a => tau (N-a))
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hh
    exact Real.le_sqrt_of_sq_le (hh.trans
      (mul_le_mul_of_nonneg_right hsize (sum_nonneg (fun _ _ => sq_nonneg _))))
  refine (sum_le_sum he).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  have hf := (mul_le_mul_of_nonneg_right hlim
    (show 0 ≤ tolerance C N + 1 by unfold tolerance; positivity)).trans h₂
  exact (add_le_add hf ((divisor_sum (limit C N) hv).trans hout)).trans_eq (by ring)


def rich (C : ℝ) (N : ℕ) (D A : Finset ℕ) (m : ℕ) : Prop :=
  (N:ℝ) / (Real.log N)^4 * (m:ℝ)⁻¹ ≤ size N m (strip C N A) ∧
  Real.log N * error C N D A m ≤ size N m D

def regular (C : ℝ) (N : ℕ) (D A : Finset ℕ) (d : ℕ) : Prop :=
  ∀ m ∈ Icc 1 (limit C N), m ∣ N-d → rich C N D A m

def irregular (C : ℝ) (N : ℕ) (D A : Finset ℕ) :=
  D.filter (fun d => ¬regular C N D A d)

theorem bad_size {C : ℝ} {N m : ℕ} {D A : Finset ℕ}
    (hl : 1 ≤ Real.log N) (hb : ¬rich C N D A m) :
    size N m D ≤ (N:ℝ) / (Real.log N)^4 * (m:ℝ)⁻¹ + Real.log N * error C N D A m := by
  have h₁ := le_abs_self (size N m D - size N m (strip C N A))
  have he : 0 ≤ error C N D A m := abs_nonneg _
  change _ ≤ error C N D A m at h₁
  unfold rich at hb
  by_cases ha : (N:ℝ) / (Real.log N)^4 * (m:ℝ)⁻¹ ≤ size N m (strip C N A)
  · exact (le_of_not_ge (fun h => hb ⟨ha,h⟩)).trans (le_add_of_nonneg_left (by positivity))
  · linarith only [h₁,le_of_not_ge ha,le_mul_of_one_le_left he hl]

theorem harm_limit {N : ℕ} {C : ℝ} (hC : 0 ≤ C) (hn : (1:ℝ) ≤ N)
    (hl : 1 ≤ Real.log N) :
    ∑ m ∈ Icc 1 (limit C N), (m:ℝ)⁻¹ ≤ 2 * Real.log N := by
  have h₁ := (price hC hl hn).1
  have hp : 0 < Real.log N := by linarith
  have hy : 0 ≤ lower C N := by unfold lower smoothScale; positivity
  have h₃ := (Nat.floor_le hy).trans (h₁.trans (Real.sqrt_le_iff.mpr
    ⟨by positivity,le_self_pow₀ hn (by decide)⟩))
  have hle : limit C N ≤ N := by exact_mod_cast h₃
  calc
    _ ≤ ∑ m ∈ Icc 1 N, (m:ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hle) (fun _ _ _ => by positivity)
    _ ≤ _ := by
      rw [← EulerBounds.harmonic_sum]
      linarith [harmonic_le_one_add_log N]

theorem discard {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ((irregular C N D A).card:ℝ) ≤ 6 * N / (Real.log N)^3 := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [total_error hC,eventually_ge_atTop 1,hg.eventually
    (eventually_ge_atTop 1)] with N he hn hl
  intro D A hs ht
  change 1 ≤ Real.log N at hl
  have hL : 0 < Real.log N := by linarith
  let J := Icc 1 (limit C N)
  let T := J.filter (fun m => ¬ rich C N D A m)
  have hsub : irregular C N D A ⊆ T.biUnion (fun m => atMod N m D) := by
    intro d hd
    obtain ⟨hm,hb⟩ := mem_filter.mp hd
    unfold regular at hb
    push Not at hb
    obtain ⟨m,hj,hdv,h⟩ := hb
    exact mem_biUnion.mpr ⟨m,mem_filter.mpr ⟨hj,h⟩,
      (mem_at (hs.1 d hm).2.le).mpr ⟨hm,hdv⟩⟩
  have hcard : ((irregular C N D A).card:ℝ) ≤ ∑ m ∈ T, size N m D := by
    unfold size
    exact_mod_cast (card_le_card hsub).trans
      (card_biUnion_le (s:=T) (t:=fun m => atMod N m D))
  have hmul : 0 ≤ (N:ℝ) / (Real.log N)^4 := by positivity
  refine (hcard.trans (sum_le_sum (fun m hm => bad_size hl (mem_filter.mp hm).2))).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg (show T ⊆ J from filter_subset _ _)
    (fun m _ _ => add_nonneg (mul_nonneg hmul (by positivity)) (mul_nonneg hL.le (abs_nonneg _)))).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have h₁ := mul_le_mul_of_nonneg_left
    (harm_limit hC (by exact_mod_cast hn : (1:ℝ) ≤ N) hl) hmul
  have h₂ := mul_le_mul_of_nonneg_left (he D A hs ht) hL.le
  exact (add_le_add h₁ h₂).trans_eq (by field_simp; ring)

theorem discard_scale {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ((irregular C N D A).card:ℝ) ≤ 6 * scale N := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [discard hC,(Real.tendsto_log_atTop.comp hg).eventually
    (eventually_ge_atTop 1)] with N h hl
  intro D A hs ht
  change 1 ≤ Real.log (Real.log N) at hl
  have ha := Real.log_natCast_nonneg N
  exact (h D A hs ht).trans ((le_mul_of_one_le_right
    (by positivity : 0 ≤ 6 * (N:ℝ) / (Real.log N)^3) (one_le_pow₀ (n:=2) hl)).trans_eq
      (by unfold scale; ring))

end
end ReflectedCounts

/-!
# The exact remaining problem with the original character tests
-/
namespace FreeReduction
open Filter Finset Real SemiprimeReduction PairedAsymptotic CharacterTransfer SwapAveraging
  OneSmall MarkedKernel MarkedUniform LocalCapacity ReflectedCounts
noncomputable section
open scoped Classical

def paid (K : ℝ) (N : ℕ) (B D : Finset ℕ) :=
  if factor N ≤ K then full N D else part N B D

def remaining (C K : ℝ) (N : ℕ) (B D A : Finset ℕ) :=
  (Restorable.free N D A \ irregular C N D A) \ paid K N B D

theorem paid_estimate {C K : ℝ} (hC : 0 ≤ C) (hk : 1 ≤ K) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ B ⊆ allSmall N, cost B ≤ K →
      ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
        ((paid K N B D).card:ℝ) ≤ LocalCapacity.bound C * K * scale N := by
  filter_upwards [pointwise hC,sharp_selection hC hk] with N hp hs
  intro he B hb hB D A h ht
  unfold paid
  split
  next hf =>
    exact (hp he D A h ht).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hf (LocalCapacity.positive hC).le) (scale_nonneg N))
  next => exact hs he B hb hB D A h ht

theorem remainder_bound {C K : ℝ} (hC : 0 ≤ C) (hk : 1 ≤ K) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ B ⊆ allSmall N, cost B ≤ K →
      ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ((Restorable.free N D A).card:ℝ) ≤ ((remaining C K N B D A).card:ℝ) +
        (6 + LocalCapacity.bound C * K) * scale N := by
  filter_upwards [paid_estimate hC hk,discard_scale hC] with N hp hi
  intro he B hb hB D A hs ht
  have hu : Restorable.free N D A ⊆ remaining C K N B D A ∪
      (irregular C N D A ∪ paid K N B D) := by
    intro d hd
    by_cases h₁ : d ∈ irregular C N D A
    · exact mem_union_right _ (mem_union_left _ h₁)
    by_cases h₂ : d ∈ paid K N B D
    · exact mem_union_right _ (mem_union_right _ h₂)
    exact mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hd,h₁⟩,h₂⟩)
  have hc := (card_le_card hu).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  rw [add_mul]
  refine le_trans ?_ (add_le_add le_rfl (add_le_add (hi D A hs ht) (hp he B hb hB D A hs ht)))
  exact_mod_cast hc

def Claim : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∃ K M : ℝ, 1 ≤ K ∧ 0 < M ∧ ∀ᶠ N : ℕ in atTop, Even N →
    ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∃ B ⊆ allSmall N, cost B ≤ K ∧ ((remaining C K N B D A).card:ℝ) ≤ M * scale N

theorem exact_remaining : Published ↔ Claim := by
  rw [ExplicitCertificates.exact_free]
  constructor
  · intro h C hC
    obtain ⟨M,hM,h₁⟩ := h C hC
    refine ⟨1,M,le_rfl,hM,?_⟩
    filter_upwards [h₁] with N hn
    intro he D A hs ht
    refine ⟨∅,empty_subset _,by simp [cost],?_⟩
    have hsub : remaining C 1 N ∅ D A ⊆ Restorable.free N D A :=
      Finset.sdiff_subset.trans Finset.sdiff_subset
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans (hn he D A hs ht)
  · intro h C hC
    obtain ⟨K,M,hk,hm,h₁⟩ := h C hC
    have hb := LocalCapacity.positive hC
    have hK := zero_lt_one.trans_le hk
    refine ⟨M + (6 + LocalCapacity.bound C * K),by positivity,?_⟩
    filter_upwards [h₁,remainder_bound hC hk] with N hn hr
    intro he D A hs ht
    obtain ⟨B,hb',hc,hu⟩ := hn he D A hs ht
    rw [add_mul]
    exact (hr he B hb' hc D A hs ht).trans (add_le_add hu le_rfl)

theorem level_limit {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, 1 ≤ levelZ N ∧ levelZ N ^ 2 ≤ limit C N := by
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [mass,scale_bound C,hg.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 1] with N hm hb hl hn
  have hq := wide_cut hC hl (ExplicitCertificates.level hn) hb
  have h₁ : (1:ℝ) ≤ ((levelZ N ^ 2:ℕ):ℝ) := by exact_mod_cast one_le_pow₀ hm.1
  exact ⟨hm.1,Nat.le_floor ((le_self_pow₀ h₁ (by decide : 4 ≠ 0)).trans hq)⟩

theorem structure_of_mem {C K : ℝ} {N d : ℕ} {B D A : Finset ℕ}
    (hd : d ∈ remaining C K N B D A) :
    d ∈ Restorable.free N D A ∧ regular C N D A d ∧ levelZ N ^ 2 < N-d ∧
    ¬ single (levelZ N) (if factor N ≤ K then allSmall N else B) (N-d) := by
  obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hd
  obtain ⟨h₃,h₄⟩ := Finset.mem_sdiff.mp h₁
  have hm := (Restorable.free_iff.mp h₃).1
  refine ⟨h₃,Classical.byContradiction fun h => h₄ (mem_filter.mpr ⟨hm,h⟩),?_⟩
  have hn : d ∉ part N (if factor N ≤ K then allSmall N else B) D := by
    unfold paid full at h₂
    split <;> rename_i h <;> simpa [h] using h₂
  exact ⟨lt_of_not_ge fun h => hn (mem_filter.mpr ⟨hm,Or.inl h⟩),
    fun h => hn (mem_filter.mpr ⟨hm,Or.inr h⟩)⟩


theorem split {C K : ℝ} {N d : ℕ} {B D A : Finset ℕ}
    (hz : 1 ≤ levelZ N) (hq : levelZ N ^ 2 ≤ limit C N)
    (hd : d ∈ remaining C K N B D A) :
    ∃ p ∈ allSmall N, p ∣ N-d ∧ rich C N D A p ∧
      ((∃ q ∈ allSmall N, q ≠ p ∧ q ∣ N-d ∧ p*q ∣ N-d ∧ p*q < N-d ∧ rich C N D A (p*q)) ∨
       (K < factor N ∧ p ∉ B ∧ (∀ q ∈ allSmall N, q ∣ N-d → q = p))) := by
  obtain ⟨_,hr,hlt,hns⟩ := structure_of_mem hd
  have hex : ∃ p ∈ allSmall N, p ∣ N-d := by
    by_contra! h
    exact hns ⟨1,mem_insert_self _ _,fun q hq hdq => (h q hq hdq).elim⟩
  obtain ⟨p,hp,hpd⟩ := hex
  obtain ⟨hpz,hp'⟩ := Nat.mem_primesLE.mp hp
  have hpl := hpz.trans ((le_self_pow₀ hz (by decide : 2 ≠ 0)).trans hq)
  refine ⟨p,hp,hpd,hr p (mem_Icc.mpr ⟨hp'.pos,hpl⟩) hpd,?_⟩
  by_cases h : ∀ q ∈ allSmall N, q ∣ N-d → q = p
  · have hE : K < factor N := lt_of_not_ge fun h' =>
      hns ⟨p,mem_insert_of_mem (by simpa [h'] using hp),h⟩
    have hn : p ∉ B := fun hpB =>
      hns ⟨p,mem_insert_of_mem (by simpa [not_le.mpr hE] using hpB),h⟩
    exact Or.inr ⟨hE,hn,h⟩
  · push Not at h
    obtain ⟨q,hq',hqd,hne⟩ := h
    obtain ⟨hqz,hpr⟩ := Nat.mem_primesLE.mp hq'
    have hcop : p.Coprime q := hp'.coprime_iff_not_dvd.mpr fun hdv =>
      hne ((hpr.eq_one_or_self_of_dvd _ hdv).resolve_left hp'.ne_one).symm
    have hm := hcop.mul_dvd_of_dvd_of_dvd hpd hqd
    have hle := (Nat.mul_le_mul hpz hqz).trans_eq (sq _).symm
    exact Or.inl ⟨q,hq',hne,hqd,hm,hle.trans_lt hlt,
      hr _ (mem_Icc.mpr ⟨Nat.mul_pos hp'.pos hpr.pos,hle.trans hq⟩) hm⟩

theorem no_two {C K : ℝ} {N d : ℕ} {B D A : Finset ℕ} (hf : factor N ≤ K)
    (hd : d ∈ remaining C K N B D A) :
    ¬ ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a*b = N-d := by
  obtain ⟨_,_,hl,h⟩ := structure_of_mem hd
  simp only [hf,ite_true,allSmall] at h
  exact fun ht => h ((semiprime ht).resolve_left (not_le.mpr hl))

end
end FreeReduction

/-!
# Small arithmetic checks at a manually chosen sieve level
-/
namespace MarkedWitness
open Finset Real SwapAveraging CharacterTransfer Restorable PaddingWitness OneSmall
noncomputable section

def dropped : Finset ℕ := {5,19,23,31,61}

theorem tests : Tests 0 128 dropped inserted := by
  intro q _ χ _
  have ha : inserted.card = 5 := by decide
  have hd : dropped.card = 5 := by decide
  refine (norm_sub_le_of_le (trivial_bound χ inserted) (trivial_bound χ dropped)).trans ?_
  rw [ha,hd,SemiprimeReduction.tolerance,Real.rpow_zero,mul_one]
  apply Real.le_sqrt_of_sq_le
  norm_num

theorem first : 5 ∈ covered 5 128 (Nat.primesLE 5) dropped := by
  classical
  refine mem_filter.mpr ⟨by decide,Or.inr ?_⟩
  unfold single
  decide +kernel

theorem second : 23 ∉ covered 5 128 (Nat.primesLE 5) dropped := by
  classical
  intro h
  rcases (mem_filter.mp h).2 with hl|⟨p,_,hp⟩
  · norm_num at hl
  · have h₃ := hp 3 (by decide) (by decide)
    have h₅ := hp 5 (by decide) (by decide)
    omega

theorem example_at_five :
    Even 128 ∧ Shape 128 dropped inserted ∧ Tests 0 128 dropped inserted ∧
    free 128 dropped inserted = {5,23} ∧
    5 ∈ covered 5 128 (Nat.primesLE 5) dropped ∧
    23 ∉ covered 5 128 (Nat.primesLE 5) dropped := by
  refine ⟨by decide,?_,tests,?_,first,second⟩
  · unfold Shape original dropped inserted
    decide +kernel
  · unfold free active dropped inserted
    decide +kernel

end
end MarkedWitness
