import GoldbachLane

/-!
# A cover of the added set refines every count on the deleted side

Each occurrence at m in the supported part of A also receives credit at
some r on the second list. This creates one row at lcm m r.
-/

namespace CrossCover
open Filter Finset Real ClassCapacity ProfileDivisors ProfileTransfer
  SwapAveraging CharacterTransfer SemiprimeReduction MaskCapacity PairedAsymptotic
  ReflectedCounts FractionalCover TwistLevels
open scoped Classical
noncomputable section

def mask (P : Finset ℕ) (u : ℕ → ℝ) (m : ℕ) := if m ∈ P then u m else 0

def covers (N : ℕ) (P : Finset ℕ) (u : ℕ → ℝ) (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, 1 ≤ ∑ m ∈ P, if m ∣ N-a then u m else 0

def joint (P Q : Finset ℕ) (u v : ℕ → ℝ) :=
  ∑ m ∈ P, ∑ r ∈ Q, u m*v r/((Nat.lcm m r).totient:ℝ)

def fits (N : ℕ) (P Q : Finset ℕ) : Prop :=
  ∀ m ∈ P, ∀ r ∈ Q, Nat.lcm m r ∈ rows N

theorem full {N : ℕ} {P S : Finset ℕ} {u : ℕ → ℝ} (hp : P ⊆ rows N)
    (hs : covers N P u S) : FractionalCover.full N (mask P u) S := by
  intro n hn
  refine (hs n hn).trans_eq ?_
  unfold credit mask
  have hh (m : ℕ) : (if m ∣ N-n then if m ∈ P then u m else 0 else 0) =
      if m ∈ P then if m ∣ N-n then u m else 0 else 0 := by
    split_ifs <;> rfl
  simp_rw [hh]
  symm
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hp]

theorem refine_row {N : ℕ} {Q V : Finset ℕ} {v : ℕ → ℝ}
    (h : covers N Q v V) (hv : ∀ n ∈ V, n < N) (m : ℕ) :
    ReflectedCounts.size N m V ≤
      ∑ r ∈ Q, v r * ReflectedCounts.size N (Nat.lcm m r) V := by
  have he (r : ℕ) : (atMod N m V).filter (fun a => r ∣ N-a) = atMod N (Nat.lcm m r) V := by
    ext a
    by_cases ha : a ∈ V
    · rw [mem_filter,mem_at (hv a ha).le,mem_at (hv a ha).le,Nat.lcm_dvd_iff,and_assoc]
    simp [atMod,fiber,ha]
  calc
    _ = ∑ _a ∈ atMod N m V, (1:ℝ) := by simp [ReflectedCounts.size]
    _ ≤ ∑ a ∈ atMod N m V, ∑ r ∈ Q, if r ∣ N-a then v r else 0 :=
      sum_le_sum (fun a ha => h a (mem_filter.mp ha).1)
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun r _ => ?_
      rw [← sum_filter,he,sum_const,nsmul_eq_mul,mul_comm]
      rfl

theorem weighted {N : ℕ} {P Q V : Finset ℕ} {u v : ℕ → ℝ} {B : ℝ}
    (hp : P ⊆ rows N) (hf : fits N P Q) (hu : ∀ m ∈ P, 0 ≤ u m)
    (hv : ∀ r ∈ Q, 0 ≤ v r) (hl : ∀ n ∈ V, n < N) (h : covers N Q v V)
    (hb : ∀ q ∈ rows N, (q.totient:ℝ)*ReflectedCounts.size N q V ≤ B) :
    score N (mask P u) V ≤ joint P Q u v * B := by
  unfold score mask joint
  simp only [ite_mul,zero_mul]
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hp,sum_mul]
  refine sum_le_sum fun m hm => (mul_le_mul_of_nonneg_left (refine_row h hl m) (hu m hm)).trans ?_
  rw [mul_sum,sum_mul]
  refine sum_le_sum fun r hr => ?_
  have hh := hf m hm r hr
  have ht := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.totient_pos.mpr (mem_Icc.mp hh).1)
  rw [← mul_assoc,div_mul_eq_mul_div,le_div_iff₀ ht]
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left (hb _ hh) (mul_nonneg (hu m hm) (hv r hr)))

theorem estimate {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
      ∀ P Q : Finset ℕ, P ⊆ rows N → fits N P Q →
        ∀ u v : ℕ → ℝ, (∀ m ∈ P, u m ∈ Set.Icc (0:ℝ) 1) → (∀ r ∈ Q, 0 ≤ v r) →
          covers N Q v A →
          mass N (mask P u) D ≤
            joint P Q u v * (coeff (C+259)*base N*(32*L N)) + 4*N/L N^4 := by
  filter_upwards [AveragedRow.progression (show 0 ≤ C+259 by positivity),
    total_error hc,ProfileSquares.asymptotics,scale_bound C] with N hf ht hn hb
  intro he D A hs htests P Q hp hfit u v hu hv hA
  have hl := (positives hn.2.2.1).1
  have hx : (1:ℝ) ≤ level N := by exact_mod_cast hl
  have hr : level N ≤ limit C N := Nat.le_floor
    ((le_self_pow₀ hx (by decide : 4 ≠ 0)).trans (wide_cut hc hn.2.1 (level_power hn.1) hb))
  have hw (m : ℕ) (_ : m ∈ rows N) : mask P u m ∈ Set.Icc (0:ℝ) 1 := by
    unfold mask
    split
    · exact hu m (by assumption)
    simp
  have ha (a : ℕ) (h : a ∈ A) := (hs.2.1 a h).2.1
  have hsub : strip C N A ⊆ A := fun _ h => (mem_core.mp h).1
  refine (FractionalCover.transfer hs hl hr hw).1.trans (add_le_add ?_ (ht D A hs htests))
  refine weighted hp hfit (fun m hm => (hu m hm).1) hv (fun a h => ha a (hsub h))
    (fun a h => hA a (hsub h)) (fun m hm => ?_)
  have hh := hf he m (mem_Icc.mp hm).1 (mem_Icc.mp hm).2 A ha
  rw [balanced,show C+259+1=C+260 by ring] at hh
  exact hh

end
end CrossCover
