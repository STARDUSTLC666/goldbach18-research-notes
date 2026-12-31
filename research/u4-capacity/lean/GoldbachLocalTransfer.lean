import GoldbachLocalMobius

/-!
# Transfer a whole sifted class using an error localized to that class
-/

namespace LocalTransfer
open Filter Finset Real PrimeFamilies ProfileDivisors DivisorMoments
  PeriodicSieve CharacterTransfer SemiprimeReduction SwapAveraging LocalSieve LocalMobius ProfileTransfer
open scoped Classical
noncomputable section

def slice (m b : ℕ) (S : Finset ℕ) := S.filter (fun n => n ≡ b [MOD m])
def row (N m b : ℕ) (J S : Finset ℕ) := (slice m b S).filter (rough N J)
def cost (N m b : ℕ) (f : ℕ → ℝ) := ∑ n ∈ slice m b (range N), f n

theorem pay {N m b : ℕ} {f : ℕ → ℝ} (h : (m:ℝ) ≠ 0) :
    cost N m b f = PeriodAverage.raw N f m b / m := by
  rw [PeriodAverage.raw,mul_div_cancel_left₀ _ h,cost,slice,sum_filter]
  rfl

theorem restrict {N m b : ℕ} {J S : Finset ℕ} {f : ℕ → ℝ}
    (hs : ∀ n ∈ S, n < N)
    (h : ∀ n < N, |exactAt N J n - f n| ≤ LocalSieve.tail N n) :
    |((row N m b J S).card:ℝ) - ∑ n ∈ slice m b S, f n| ≤ cost N m b (LocalSieve.tail N) := by
  have hc : ((row N m b J S).card:ℝ) = ∑ n ∈ slice m b S, exactAt N J n := by
    simp only [exactAt,← sum_filter,sum_const,nsmul_eq_mul,mul_one,row]
  have hv : slice m b S ⊆ slice m b (range N) :=
    filter_subset_filter _ (fun n hn => mem_range.mpr (hs _ hn))
  rw [hc,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun n hn =>
    h n (hs _ (mem_filter.mp hn).1)).trans ?_)
  exact sum_le_sum_of_subset_of_nonneg hv fun n _ _ => tail_nonneg N n

theorem approximate {C : ℝ} {N m : ℕ} {D A : Finset ℕ} (hs : Shape N D A)
    (ht : Tests C N D A) (hn : 1 ≤ N) (hm : 1 ≤ m) (hQ : m ≤ level N ^ 2)
    (hx : 1 ≤ level N) (b : ℕ) (J : Finset ℕ) :
    (∑ d ∈ slice m b D, cutoff N J d) - (∑ a ∈ slice m b A, cutoff N J a) ≤
      (level N:ℝ)^4 * (tolerance C N + 1) := by
  let G := fun i n => if n ≡ b [MOD m] then mask N J i n else 0
  have h₀ : (1:ℝ) ≤ level N := by exact_mod_cast hx
  have htol : 0 ≤ tolerance C N + 1 := by unfold tolerance; have := log_natCast_nonneg N; positivity
  have h₁ (i : ℕ) (hi : i ∈ Icc 1 (level N)) :
      (∑ d ∈ D, G i d) - (∑ a ∈ A, G i a) ≤
        (level N:ℝ)^3 * ((tolerance C N + 1) * 1) := by
    obtain ⟨hi',hi''⟩ := mem_Icc.mp hi
    have hm' : ((m*i:ℕ):ℝ) ≤ (level N:ℝ)^3 := by
      exact_mod_cast (Nat.mul_le_mul hQ hi'').trans_eq (pow_succ _ 2).symm
    have hp : PeriodicAt (m*i) (G i) := by
      intro x y h
      have hc := h.of_dvd (dvd_mul_right m i)
      have hd := h.of_dvd (dvd_mul_left i m)
      simp only [G,mask,show x ≡ b [MOD m] ↔ y ≡ b [MOD m] from
        ⟨fun t => hc.symm.trans t,fun t => hc.trans t⟩,show x ≡ N [MOD i] ↔ y ≡ N [MOD i] from
        ⟨fun t => hd.symm.trans t,fun t => hd.trans t⟩]
    have hbound (n : ℕ) : |G i n| ≤ 1 := by
      have hμ : |(ArithmeticFunction.moebius i:ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=i)
      unfold G mask
      split_ifs <;> first | exact hμ | norm_num
    exact (component_transfer hs ht (Nat.mul_pos hm hi')
      ((hm'.trans (pow_le_pow_right₀ h₀ (by decide : 3 ≤ 8))).trans (level_power hn)) hp hbound).trans
        (mul_le_mul_of_nonneg_right hm' (by positivity))
  have hh := sum_le_sum h₁
  unfold cutoff slice
  rw [sum_comm,sum_comm (s:=A.filter _)]
  simp_rw [sum_filter]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] at hh
  exact hh.trans_eq (by ring)

theorem transfer {C : ℝ} :
    ∀ᶠ N : ℕ in atTop, ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ m : ℕ, 1 ≤ m → m ≤ level N ^ 2 → ∀ b : ℕ, ∀ J : Finset ℕ, tiny N J →
    ((row N m b J D).card:ℝ) ≤ (row N m b J A).card +
      (level N:ℝ)^4 * (tolerance C N + 1) + 2 * cost N m b (LocalSieve.tail N) := by
  filter_upwards [LocalMobius.error,ProfileSquares.asymptotics] with N hh hn
  intro D A hs ht m hm hQ b J hJ
  have hd := restrict (m:=m) (b:=b) (S:=D) (fun _ h => (hs.1 _ h).2) (hh J hJ)
  have ha := restrict (m:=m) (b:=b) (S:=A) (fun _ h => (hs.2.1 _ h).2.1) (hh J hJ)
  have hu := approximate hs ht hn.1 hm hQ (positives hn.2.2.1).1 b J
  linarith only [(abs_le.mp hd).2,(abs_le.mp ha).1,hu]

end
end LocalTransfer
