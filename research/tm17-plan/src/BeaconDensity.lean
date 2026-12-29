import BeaconPositions
import Mathlib.NumberTheory.Chebyshev
/-! Every adaptive schedule selects a density-one set of even rows.
These are scheduled rows, independent of any earlier halt. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace TM17.Beacon.Plan
open Filter Topology
variable (f : ℕ → Bool)

theorem zeroMissDensity :
    Tendsto (fun x : ℕ => ((misses f x).card : ℝ) / ((x+1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  have nat : Tendsto (fun x : ℕ => ((x+1 : ℕ) : ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    exact tendsto_add_atTop_nat 1
  have r : Tendsto (fun x : ℕ => (Real.log 4+1)/Real.log ((x+1 : ℕ) : ℝ))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp nat)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds r ?_ ?_
  · exact Eventually.of_forall (fun x => by positivity)
  filter_upwards [nat.eventually (Chebyshev.eventually_primeCounting_le (show (0:ℝ)<1 by norm_num))]
    with x hx
  rw [Nat.floor_natCast] at hx
  have h : ((misses f x).card : ℝ) ≤ (Nat.primeCounting (x+1) : ℝ) := by
    exact_mod_cast missBound f x
  rw [div_le_iff₀ (by positivity : 0 < ((x+1 : ℕ) : ℝ))]
  calc
    _ ≤ _ := h.trans hx
    _ = _ := by ring

theorem evenMissDensity :
    Tendsto (fun n : ℕ => ((misses f (2*n+4)).card : ℝ)/(n : ℝ)) atTop (𝓝 0) := by
  have grow : Tendsto (fun n : ℕ => 2*n+4) atTop atTop :=
    tendsto_atTop_mono (f:=fun n : ℕ => n) (fun _ => by omega) tendsto_id
  have r := ((zeroMissDensity f).comp grow).mul_const 7
  rw [zero_mul] at r
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds r ?_ ?_
  · exact Eventually.of_forall (fun n => by positivity)
  filter_upwards [eventually_ge_atTop 1] with n hn
  dsimp
  have h : 0<(n : ℝ) := by exact_mod_cast (show 0<n by omega)
  have e : ((2*n+4+1 : ℕ) : ℝ) ≤ 7*(n : ℝ) := by
    exact_mod_cast (show 2*n+4+1≤7*n by omega)
  rw [div_le_iff₀ h,mul_assoc,div_mul_eq_mul_div₀,le_div_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left e (by positivity)

theorem isMissed {m x : ℕ} (lo : 6≤m) (hi : m≤x) (ev : 2∣m) (no : ¬Chosen f m) :
    m ∈ misses f x := by
  have h := (pairCells f lo ev).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),lo,ev,?_⟩
  exact Bool.eq_false_iff.mpr (fun y => no (h.mp y))

/-- Every prime p≥7 forces a gap on one of its sides.
One gap can account for at most two such primes. -/
theorem missLower (x : ℕ) :
    Nat.primeCounting (x-1) ≤ 3+2*(misses f x).card := by
  let a := (misses f x).image (fun n => n+1)
  let b := (misses f x).image (fun n => n-1)
  have sub : (x-1).primesLE ⊆ (6:ℕ).primesLE ∪ (a ∪ b) := by
    intro p hp
    obtain ⟨le,q⟩ := Nat.mem_primesLE.mp hp
    by_cases small : p≤6
    · exact Finset.mem_union_left _ (Nat.mem_primesLE.mpr ⟨small,q⟩)
    have odd := q.eq_two_or_odd
    apply Finset.mem_union_right
    by_cases h : Chosen f (p-1)
    · obtain ⟨k,e⟩ := h
      have w := (wideIff f (line f k)).mpr (Or.inl (by rw [show line f k+1=p by omega];exact q))
      have missed := isMissed f (m:=line f k+2) (x:=x) (by omega) (by omega) (by omega)
        (fun g => (chosenNext f k).mp g w)
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,missed,by omega⟩)
    have missed := isMissed f (m:=p-1) (x:=x) (by omega) (by omega) (by omega) h
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,missed,by omega⟩)
  rw [←Nat.primesLE_card_eq_primeCounting]
  have c := Finset.card_le_card sub
  have d := Finset.card_union_le (6:ℕ).primesLE (a ∪ b)
  have u := Finset.card_union_le a b
  have i : a.card ≤ (misses f x).card := Finset.card_image_le
  have j : b.card ≤ (misses f x).card := Finset.card_image_le
  have e : (6:ℕ).primesLE.card=3 := by decide +kernel
  omega

/-- The constant-false policy greedily minimizes the row at each index,
even against schedules that may take longer jumps. -/
theorem greedyOptimal (s : ℕ → ℕ) (base : 6≤s 0)
    (ev : ∀ i, 2∣s i) (inc : ∀ i, s i+2≤s (i+1))
    (guard : ∀ i, (s i+1).Prime → s i+4≤s (i+1)) (k : ℕ) :
    line (fun _ => false) k ≤ s k := by
  induction k with
  | zero => exact base
  | succ k ih =>
    have a := linear (fun _ => false) k
    have b := inc k
    have e := ev k
    rw [stepLine]
    split <;> rename_i h
    · by_cases eq : line (fun _ => false) k=s k
      · have g := (wideIff _ _).mp h
        rw [eq] at g ⊢
        exact guard k (g.resolve_right (fun m => Bool.false_ne_true m.2))
      omega
    omega

end TM17.Beacon.Plan
#print axioms TM17.Beacon.Plan.zeroMissDensity
#print axioms TM17.Beacon.Plan.evenMissDensity

#print axioms TM17.Beacon.Plan.missLower
#print axioms TM17.Beacon.Plan.greedyOptimal
