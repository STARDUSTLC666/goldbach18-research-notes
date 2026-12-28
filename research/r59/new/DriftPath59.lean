import DriftCost59
/-! Cut a direction-changing transit at exactly one primitive return.
The actual tape is used throughout, including the path after the cut. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Goldbach18.Drift59
open Function Seed55 Twin33 Cross48 Strip58
variable {k D : ℕ} {M : Machine k} {a b : Fin k} {l h i j : ℤ}

theorem projected (w : Line M l h a i b j) :
    ∃ n, (follow M)^[n] a=b ∧ j=i+travel M a n ∧
      ∀ m ≤ n, Line M l h a i ((follow M)^[m] a) (i+travel M a m) ∧
        Line M l h ((follow M)^[m] a) (i+travel M a m) b j := by
  induction w with
  | refl =>
    refine ⟨0,rfl,by simp [travel],?_⟩
    intro m z
    rw [show m=0 by omega,travel,add_zero,iterate_zero_apply]
    exact ⟨.refl _ _,.refl _ _⟩
  | @next a b c i j t d x y z g p ih =>
    obtain ⟨n,Q,E,R⟩ := ih
    have fst : follow M a=b := by simp [follow,z]
    have vel : speed M a=dir d := by simp [speed,z]
    refine ⟨n+1,by rw [iterate_succ_apply,fst,Q],by rw [travel,vel,fst];omega,?_⟩
    intro m le
    cases m with
    | zero =>
      rw [travel,add_zero,iterate_zero_apply]
      exact ⟨.refl _ _,.next x y z g p⟩
    | succ m =>
      rw [iterate_succ_apply,travel,vel,fst,← add_assoc,←g]
      obtain ⟨u,v⟩ := R m (by omega)
      exact ⟨.next x y z g u,v⟩

def Compatible (M : Machine k) (D : ℕ) := ∀ d ∈ strides M, d ∣ D

theorem primitive (ok : Compatible M D) (w : Line M l h a i a j) (ne : i ≠ j) :
    ∃ u, Line M l h a i a u ∧ Line M l h a u a j ∧
      (i < j → i < u) ∧ (j < i → u < i) ∧ (u-i).natAbs ∣ D := by
  obtain ⟨n,Q,E,R⟩ := projected w
  have pos : 0 < n := by
    by_contra! z
    rw [show n=0 by omega,travel] at E
    omega
  have per : IsPeriodicPt (follow M) n a := Q
  let p := minimalPeriod (follow M) a
  obtain ⟨u,v⟩ := R p (per.minimalPeriod_le pos)
  rw [show (follow M)^[p] a=a from iterate_minimalPeriod] at u v
  obtain ⟨m,hm⟩ := per.minimalPeriod_dvd
  rw [hm,multiple] at E
  change j=i+↑m*travel M a p at E
  have plus : i < j → 0 < travel M a p := by
    intro lt
    by_contra! g
    have := mul_nonpos_of_nonneg_of_nonpos (show (0:ℤ) ≤ m by omega) g
    omega
  have minus : j < i → travel M a p < 0 := by
    intro lt
    by_contra! g
    have := mul_nonneg (show (0:ℤ) ≤ m by omega) g
    omega
  refine ⟨_,u,v,by omega,by omega,?_⟩
  rw [show i+travel M a p-i=travel M a p by omega]
  by_cases small : (travel M a p).natAbs=1
  · rw [small]; exact one_dvd _
  exact ok _ (belongs.mpr ⟨by omega,a,rfl⟩)

end Goldbach18.Drift59
#print axioms Goldbach18.Drift59.projected
#print axioms Goldbach18.Drift59.primitive
