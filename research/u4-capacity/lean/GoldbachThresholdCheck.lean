import GoldbachFamily
import GoldbachThreshold

/-!
Two independent statement checks for equations (9) and (10),
followed by matching bounds for the cost of covering a prescribed swap.
The first allows uncovered mass in addition to the divisor cost.
The second expands the restriction on a fixed sequence of prime lists.
No statement of the full U4 conjecture is asserted here.
-/

namespace CoverCost
open Filter Finset Real
open scoped Classical

theorem with_deficit (C : ℝ) (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ,
      (∀ p ∈ D, p.Prime ∧ p < N) →
      (∀ n ∈ A, 2 ≤ n ∧ n < N ∧ ¬n.Prime) →
      D.card = A.card →
      (let S := ((Ioo 1 N).filter Nat.Prime \ D) ∪ A
       ∀ x ∈ S, ∀ y ∈ S, x+y ≠ N) →
      (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q:ℝ) ≤ √N →
        ‖(∑ n ∈ A, χ (n : ZMod q)) - (∑ p ∈ D, χ (p : ZMod q))‖ ≤
          √N * (log N)^C) →
      ∀ S : Finset ℕ, (S = D ∨ S = A) →
      let L := log N
      let X := ⌊exp (L / 16)⌋₊
      ∀ w : ℕ → ℝ, (∀ d ∈ Icc 1 X, 0 ≤ w d ∧ w d ≤ 1) →
      ∀ K R : ℝ,
      L * (∑ d ∈ Icc 1 X, w d / (d.totient:ℝ)) ≤ K * log L →
      (∑ n ∈ S, (1 - min 1 (∑ d ∈ Icc 1 X, if d ∣ N-n then w d else 0))) ≤
        R * ((N:ℝ) * log L ^ 2 / L^3) →
      (D.card:ℝ) ≤
        (32*(6*2097152*(2*(C+259+1)+12)+1)*K+4+R)*((N:ℝ)*log L ^ 2 / L^3) := by
  filter_upwards [FractionalCover.estimate hc,ProfileSquares.asymptotics] with N h hn
  intro he D A hd ha hcard hp ht S hs L X w hw K R hk hr
  have H := h he D A ⟨hd,ha,hcard,hp⟩ ht w hw
  have hm : FractionalCover.mass N w S ≤ FractionalCover.upper C N w :=
    hs.elim (fun hs => hs.symm ▸ H.1) (fun hs => hs.symm ▸ H.2)
  have hcount : S.card = D.card := hs.elim (fun e => by rw [e]) (fun e => by rw [e,hcard])
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,hcount] at hr
  change (D.card:ℝ) - FractionalCover.mass N w S ≤ R*PairedAsymptotic.scale N at hr
  have hl : 1 ≤ L := hn.2.1
  have hell : 1 ≤ log L := hn.2.2.1
  have hpos : 0 < L := zero_lt_one.trans_le hl
  have hconst : 0 < ClassCapacity.coeff (C+259) := ClassCapacity.coeff_pos (by positivity)
  have hcost := mul_le_mul_of_nonneg_right hk
    (mul_nonneg (show 0 ≤ 32*ClassCapacity.coeff (C+259) by positivity)
      (MaskCapacity.base_nonneg (N:=N) hl))
  have hsmall : (N:ℝ) / L^4 ≤ PairedAsymptotic.scale N := by
    exact (div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by positivity : 0 < L^3)
      (pow_le_pow_right₀ hl (by decide : 3 ≤ 4))).trans (div_le_div_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hell)) (by positivity))
  change L * FractionalCover.cost N w * _ ≤ _ at hcost
  change (D.card:ℝ) ≤ (32*ClassCapacity.coeff (C+259)*K+4+R)*PairedAsymptotic.scale N
  rw [add_mul,add_mul]
  refine (sub_le_iff_le_add'.mp hr).trans (add_le_add_left (hm.trans ?_) _)
  unfold FractionalCover.upper
  rw [mul_div_assoc]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left hsmall (by norm_num))
  rw [← MaskCapacity.base_scale]
  unfold L at hcost
  exact le_trans (le_of_eq (by ring)) (hcost.trans_eq (by ring))

theorem long_lists (P : ℕ → Finset ℕ)
    (legal : ∀ᶠ N : ℕ in atTop, ∀ p ∈ P N, p.Prime ∧ N.Coprime p ∧
      log N < p ∧ (p:ℝ) ≤ 32 * log N)
    (long : ∀ K : ℝ, 0 < K → ∀ᶠ N : ℕ in atTop, K*log (log N) < (P N).card)
    (line : ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ ≠ 1 →
      ∀ {z : ℂ}, χ.LFunction z = 0 → 0 < z.re → z.re < 1 → z.re = 1/2) :
    (∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∀ D A : Finset ℕ,
      (∀ p ∈ D, p.Prime ∧ p < N) →
      (∀ n ∈ A, 2 ≤ n ∧ n < N ∧ ¬n.Prime) →
      D.card = A.card →
      (let S := ((Ioo 1 N).filter Nat.Prime \ D) ∪ A
       ∀ x ∈ S, ∀ y ∈ S, x+y ≠ N) →
      (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q:ℝ) ≤ √N →
        ‖(∑ n ∈ A, χ (n : ZMod q)) - (∑ p ∈ D, χ (p : ZMod q))‖ ≤
          √N * (log N)^(20:ℝ)) →
      (∀ p ∈ D, N < 64*p ∧ 2*p ≤ N) →
      (∀ n ∈ A, N < 4096*n ∧ 4*n ≤ N ∧
        ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ u < v ∧ u*v=n ∧ (v:ℝ) ≤ 32*√N*log N) →
      (∀ n ∈ D ∪ A, ¬(N-n).Prime ∧ ∃ p ∈ P N, p ∣ N-n) →
      (D.card:ℝ) ≤ B*((N:ℝ)*(log (log N))^2 / (log N)^3)) ↔
    ∀ᶠ N : ℕ in atTop, Even N → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=N := by
  rw [← ListThreshold.above (P:=P) legal long line]
  constructor
  · rintro ⟨B,hB,h⟩
    refine ⟨B,hB,?_⟩
    filter_upwards [h] with N hn
    intro he D A hs ht hb
    apply hn he D A hs.1 hs.2.1 hs.2.2.1 hs.2.2.2 ht
      (fun p hp => (hb.1.1 p hp).1) (fun a ha => (hb.1.2 a ha).1)
    intro n hmem
    rcases mem_union.mp hmem with h'|h'
    · exact ⟨(hb.1.1 n h').2.1,hb.2.1 n h'⟩
    exact ⟨(hb.1.2 n h').2.1,hb.2.2 n h'⟩
  rintro ⟨B,hB,h⟩
  refine ⟨B,hB,?_⟩
  filter_upwards [h,legal] with N hn hv
  intro he D A hd ha hc hp ht hd' ha' hm
  have mark (n : ℕ) (h : n ∈ D ∪ A) : MarkedSwap.marked N n := by
    obtain ⟨hn,p,hp',hpd⟩ := hm n h
    exact ⟨hn,p,(hv p hp').1,(hv p hp').2.1,(hv p hp').2.2.1,(hv p hp').2.2.2,hpd⟩
  exact hn he D A ⟨hd,ha,hc,hp⟩ ht
    ⟨⟨fun p h' => ⟨hd' p h',mark p (mem_union_left _ h')⟩,
       fun a h' => ⟨ha' a h',mark a (mem_union_right _ h')⟩⟩,
      fun d h' => (hm d (mem_union_left _ h')).2,
      fun a h' => (hm a (mem_union_right _ h')).2⟩

/- Even for fractional covers using all the allowed composite divisors,
   covering half of a prescribed witness requires cost at least a constant
   times the length of the prime list divided by log N. -/
open TwistLevels TwistStats MaskCapacity FixedCapacity ListThreshold FractionalCover
  SwapAveraging CharacterTransfer PsiWindow

theorem half_cover_cost :
    ∀ᶠ N : ℕ in atTop, Even N → ¬ represented N →
      Far N 0 ∨ ∀ P : Finset ℕ, band N (L N) P → 0 < P.card →
        (P.card:ℝ) ≤ ell N^2 →
        ∃ D A, Shape N D A ∧ Tests 20 N D A ∧ both N P D A ∧
          (P.card:ℝ)*base N ≤ 17179869184*D.card ∧
          ∀ w : ℕ → ℝ, (∀ d ∈ rows N, w d ∈ Set.Icc (0:ℝ) 1) →
          ((D.card:ℝ) ≤ 2*FractionalCover.mass N w D ∨
           (A.card:ℝ) ≤ 2*FractionalCover.mass N w A) →
          (P.card:ℝ) ≤ 2199023255552 * ClassCapacity.coeff (20+259) * log N * cost N w := by
  filter_upwards [ListThreshold.threshold, FractionalCover.estimate (by norm_num : (0:ℝ) ≤ 20),
    ProfileSquares.asymptotics, grow.eventually (eventually_ge_atTop 274877906944)]
    with N ht hu hn hl
  intro he hmiss
  rcases ht he hmiss with hz|h
  · exact Or.inl hz
  right
  intro P hP hp hm
  obtain ⟨D,A,hs,hT,hb,hsize,_⟩ := h P hP hp hm
  refine ⟨D,A,hs,hT,hb,hsize,?_⟩
  intro w hw hhalf
  have hu' := hu he D A hs hT w hw
  have hbound : (D.card:ℝ) ≤ 2 * FractionalCover.upper 20 N w := by
    rw [← hs.2.2.1] at hhalf
    rcases hhalf with h'|h'
    · exact h'.trans (mul_le_mul_of_nonneg_left hu'.1 (by norm_num))
    exact h'.trans (mul_le_mul_of_nonneg_left hu'.2 (by norm_num))
  change 274877906944 ≤ log N at hl
  have hx : 0 < log N := zero_lt_one.trans_le hn.2.1
  have hy : 0 < log (log N) := zero_lt_one.trans_le hn.2.2.1
  have hn' := hn.1
  have hg : 0 < base N := by unfold base; positivity
  have hsmall : 68719476736 * (4*N / (log N)^4) ≤ (P.card:ℝ) * base N := by
    refine le_trans ?_ (le_mul_of_one_le_left hg.le (by exact_mod_cast hp))
    unfold base
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have hlog : 274877906944 ≤ log (log N) * log N :=
      hl.trans (le_mul_of_one_le_left hx.le hn.2.2.1)
    linarith only [mul_le_mul_of_nonneg_right hlog
      (show 0 ≤ (N:ℝ)*(log N)^3 by positivity)]
  apply le_of_mul_le_mul_right _ hg
  unfold FractionalCover.upper at hbound
  have hmass : (P.card:ℝ) * base N ≤ 68719476736 *
      (cost N w * (ClassCapacity.coeff (20+259) * base N * (32 * log N))) := by
    have combine : ∀ x y z e : ℝ, x ≤ 17179869184 * y → y ≤ 2*(z+e) →
        68719476736*e ≤ x → x ≤ 68719476736*z := by
      intro x y z e hy hz he'
      linarith only [hy,hz,he']
    exact combine _ _ _ _ hsize hbound hsmall
  exact hmass.trans_eq (by ring)

/- The list itself gives weights of the same order and covers both
   sides completely. -/
theorem prime_cover_cost :
    ∀ᶠ N : ℕ in atTop, ∀ P : Finset ℕ, band N (L N) P →
      ∃ w : ℕ → ℝ, (∀ d ∈ rows N, w d ∈ Set.Icc (0:ℝ) 1) ∧
        log N * cost N w ≤ 2*P.card ∧
        ∀ S : Finset ℕ, TagCover.covers N P S → FractionalCover.full N w S := by
  filter_upwards [ClassParameters.levels,grow.eventually (eventually_ge_atTop 32)]
    with N hv hl
  change 32 ≤ log N at hl
  have hh : 1 ≤ log N := by linarith
  have hpos : 0 < log N := zero_lt_one.trans_le hh
  intro P hp
  have hsub : P ⊆ rows N := by
    intro p hm
    refine mem_Icc.mpr ⟨(hp p hm).1.pos, Nat.cast_le (α:=ℝ) |>.mp ?_⟩
    refine (hp p hm).2.2.2.trans (le_trans ?_ hv.2.2.1)
    change 32 * log N ≤ log N^5
    refine (mul_le_mul_of_nonneg_right hl hpos.le).trans ?_
    rw [← sq]
    exact pow_le_pow_right₀ hh (by decide)
  let w : ℕ → ℝ := fun d => if d ∈ P then 1 else 0
  have hw (d : ℕ) : w d ∈ Set.Icc (0:ℝ) 1 := by
    unfold w
    split <;> simp
  refine ⟨w,fun d _ => hw d,?_,?_⟩
  · have hc : cost N w = ∑ p ∈ P, w p / (p.totient:ℝ) :=
      (sum_subset hsub (fun p _ h => by simp [w,h])).symm
    rw [hc,mul_sum]
    refine (sum_le_sum (g:=fun _ => (2:ℝ)) (fun p h => ?_)).trans_eq
      (by rw [sum_const,nsmul_eq_mul,mul_comm])
    have hr := (hp p h).1
    have hm : log N < p := (hp p h).2.2.1
    simp only [w,ite_eq_left h,Nat.totient_prime hr,Nat.cast_sub hr.one_lt.le,Nat.cast_one]
    rw [← mul_div_assoc,div_le_iff₀ (by linarith)]
    linarith
  intro S hs n hn
  obtain ⟨p,hp',hd⟩ := hs n hn
  have he : (if p ∣ N-n then w p else 0) = 1 := by simp [hd,w,hp']
  unfold credit
  refine he.ge.trans ?_
  exact single_le_sum (f:=fun d => if d ∣ N-n then w d else 0)
    (fun i _ => by split; exact (hw i).1; exact le_rfl) (hsub hp')

end CoverCost
