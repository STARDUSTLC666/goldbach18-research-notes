import GoldbachLeak

/-!
# Sparse sets of allowed pairs of prime divisors
-/

namespace NeighborRows
open Filter Finset Real ClassCapacity ProfileDivisors ProfileTransfer
  SwapAveraging CharacterTransfer SemiprimeReduction MaskCapacity PairedAsymptotic
  ReflectedCounts FractionalCover TwistLevels TwistStats CrossCover Restorable
open scoped Classical
noncomputable section

def edges (P : Finset ℕ) (R : ℕ → Finset ℕ) := ∑ m ∈ P, ((R m).card:ℝ)
def loops (P : Finset ℕ) (R : ℕ → Finset ℕ) := P.filter fun m => m ∈ R m

def admissible (N : ℕ) (P : Finset ℕ) (R : ℕ → Finset ℕ) :=
  band N (L N) P ∧ ∀ m ∈ P, band N (L N) (R m)

theorem cost_bound {N : ℕ} {P : Finset ℕ} {R : ℕ → Finset ℕ} (hl : 0 < L N)
    (hp : admissible N P R) :
    L N^2 * price P R ≤ 4*edges P R + 2*L N*(loops P R).card := by
  unfold price
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ P, ∑ r ∈ R p, ((4:ℝ) + if r = p then 2*L N else 0) := by
      refine sum_le_sum fun p hp' => ?_
      rw [mul_sum]
      refine sum_le_sum fun r hr' => ?_
      have h := hp.2 p hp' r hr'
      simpa only [ones,one_mul] using CrossCover.cell (hp.1 p hp').1 h.1 hl
        (hp.1 p hp').2.2.1 h.2.2.1
    _ = _ := by
      simp_rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq']
      rw [← sum_filter,sum_const,nsmul_eq_mul,← sum_mul,edges,loops]
      ring

theorem graph_bound {C : ℝ} (hc : 0 ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
        ∀ (P : Finset ℕ) (R : ℕ → Finset ℕ), admissible N P R →
          ∀ K H : ℝ, edges P R ≤ K*L N*ell N → ((loops P R).card:ℝ) ≤ H*ell N →
            (D.card:ℝ) ≤ (excess N P D A).card + loss N P R A +
              (B+32*coeff (C+259)*(4*K+2*H)+5)*scale N := by
  obtain ⟨B,hB,h⟩ := bound hc
  refine ⟨B,hB,?_⟩
  filter_upwards [h,CrossCover.valid,grow.eventually (eventually_gt_atTop 0)] with N hb hv hl
  intro he D A hs ht P R hp K H hk hh
  have ho : ok N P R := by
    intro m hm
    obtain ⟨hm₁,hm₂⟩ := hv P (R m) hp.1 (hp.2 m hm)
    exact ⟨(hp.1 m hm).1.two_le,(mem_Icc.mp (hm₁ hm)).2,hm₂ m hm⟩
  refine hb he D A hs ht P R ho _ ?_
  apply le_of_mul_le_mul_left _ hl
  linarith only [cost_bound hl hp,hk,mul_le_mul_of_nonneg_left hh hl.le]

def linked (N : ℕ) (P : Finset ℕ) (R : ℕ → Finset ℕ) (A : Finset ℕ) :=
  ∀ a ∈ A, ¬(N-a).Prime → ∀ p ∈ P, p ∣ N-a → ∃ r ∈ R p, r ∣ N-a

theorem closed {C : ℝ} (hc : 0 ≤ C) (K H : ℝ) (hk : 0 ≤ K) (hh : 0 ≤ H) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, Even N →
      ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
        ∀ (P : Finset ℕ) (R : ℕ → Finset ℕ), admissible N P R →
          edges P R ≤ K*L N*ell N → ((loops P R).card:ℝ) ≤ H*ell N →
          TagCover.covers N P (free N D A) → linked N P R A → (D.card:ℝ) ≤ B*scale N := by
  obtain ⟨B,hB,h⟩ := graph_bound hc
  have hpos := coeff_pos (by positivity : 0 ≤ C+259)
  refine ⟨B+32*coeff (C+259)*(4*K+2*H)+5,by positivity,?_⟩
  filter_upwards [h] with N hb
  intro he D A hs ht P R hp h₁ h₂ hd ha
  have hm (p : ℕ) (h : p ∈ P) : miss N p (R p) A = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro a hm
    obtain ⟨hv,hn,hg⟩ := mem_filter.mp hm
    have hh' : a ∈ A := (mem_filter.mp hv).1
    exact hg (ha a hh' hn p h ((mem_at (hs.2.1 a hh').2.1.le).mp hv).2)
  have hz : loss N P R A = 0 := sum_eq_zero (fun p hh' => by simp [hm p hh'])
  have hu := hb he D A hs ht P R hp K H h₁ h₂
  simpa [excess,TagCover.full hd,hz] using hu

end
end NeighborRows
