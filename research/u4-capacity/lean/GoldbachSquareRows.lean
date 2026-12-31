import GoldbachFullMoment

/-!
# Restricting a simultaneous row estimate to a quotient by a fixed divisor
-/

namespace SquareRows
open Filter Finset Real ReflectedCounts PrimePrefix ProfileDivisors
open scoped Classical
noncomputable section

def reflect (N q n : ℕ) := N - (N-n)/q
def covers (N q : ℕ) (R : Finset ℕ) := ∀ n ∈ R, n < N ∧ q ∣ N-n

theorem back (N q n : ℕ) : N - reflect N q n = (N-n)/q :=
  Nat.sub_sub_self ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))

theorem below {N q : ℕ} {R : Finset ℕ} (hq : 1 ≤ q) (hr : covers N q R) :
    ∀ u ∈ R.image (reflect N q), u < N := by
  intro u hu
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hu
  obtain ⟨h₁,h₂⟩ := hr n hn
  have hp := Nat.sub_pos_of_lt h₁
  exact Nat.sub_lt (by omega) (Nat.div_pos (Nat.le_of_dvd hp h₂) hq)

theorem injective {N q : ℕ} {R : Finset ℕ} (hr : covers N q R) :
    Set.InjOn (reflect N q) (R : Set ℕ) := by
  intro a ha b hb he
  have h : (N-a)/q = (N-b)/q := by rw [← back,← back,he]
  have h' := congrArg (q * ·) h
  rw [Nat.mul_div_cancel' (hr _ ha).2,Nat.mul_div_cancel' (hr _ hb).2] at h'
  have h₁ := (hr _ ha).1
  have h₂ := (hr _ hb).1
  omega

theorem row {N q : ℕ} {R S : Finset ℕ} {H : ℝ} (hq : 1 ≤ q) (hle : q ≤ short N)
    (hr : covers N q R) (hs : R ⊆ S)
    (h : ∀ m ∈ FractionalCover.rows N, (m.totient:ℝ)*size N m S ≤ H) :
    RowMoment.controls N (R.image (reflect N q)) (H / q.totient) := by
  intro m hm
  obtain ⟨hm₁,hm₂⟩ := mem_Icc.mp hm
  have hc : size N m (R.image (reflect N q)) ≤ size N (q*m) S := by
    have hsub : atMod N m (R.image (reflect N q)) ⊆ (atMod N (q*m) S).image (reflect N q) := by
      intro u hu
      have hu' := (mem_filter.mp hu).1
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hu'
      obtain ⟨hn₁,hn₂⟩ := hr _ hn
      have hd := ((mem_at (below hq hr _ hu').le).mp hu).2
      rw [back,Nat.dvd_div_iff_mul_dvd hn₂] at hd
      exact mem_image.mpr ⟨n,(mem_at hn₁.le).mpr ⟨hs hn,hd⟩,rfl⟩
    exact Nat.cast_le.mpr ((card_le_card hsub).trans card_image_le)
  have hm' : q*m ∈ FractionalCover.rows N :=
    mem_Icc.mpr ⟨Nat.mul_pos hq hm₁,(Nat.mul_le_mul hle hm₂).trans (short_square _)⟩
  have ht : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  rw [le_div_iff₀ ht,mul_comm _ (q.totient:ℝ),← mul_assoc]
  refine le_trans (mul_le_mul ?_ hc (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (h _ hm')
  exact_mod_cast Nat.totient_super_multiplicative q m

theorem quotient_moment (B : ℝ) (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, 0 < log N → 1 ≤ level N →
      ∀ S : Finset ℕ, ∀ H : ℝ, 0 ≤ H →
      (∀ m ∈ FractionalCover.rows N, (m.totient:ℝ)*size N m S ≤ H) →
      ∀ q : ℕ, 1 ≤ q → q ≤ short N → ∀ R ⊆ S, covers N q R →
      ∑ n ∈ R, exp (((N-n)/q).primeFactors.card * B) ≤
        K * (H / q.totient) * exp (PrimeTilt.mean N (fun _ => B)) := by
  obtain ⟨K,hK,hm⟩ := RowMoment.moment B hB
  refine ⟨K,hK,fun N hl hx S H hH h q hq hle R hs hr => ?_⟩
  have hw := hm N hl hx _ (below hq hr) _ (div_nonneg hH (Nat.cast_nonneg _))
    (row hq hle hr hs h) (fun _ => B) (fun _ _ => ⟨hB,le_rfl⟩)
  rw [sum_image (injective hr)] at hw
  simpa only [back,PrimeTilt.size,sum_const,nsmul_eq_mul] using hw

end
end SquareRows
