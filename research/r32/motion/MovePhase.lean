import MovePair
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 3200000
namespace New18.Motion
open Tick
variable {t k : ℕ}

lemma from_phase (h : FirstBad (2*k+4)) (l : schedule (k+1)<t) :
    (reading t ↔ t%2=schedule (k+1)%2) ∧
    (writing t ↔ t%2≠schedule (k+1)%2) := by
  unfold reading writing
  rw [full_run]
  let s := schedule (k+1)
  change s<t at l
  change (_ ↔ t%2=s%2) ∧ (_ ↔ t%2≠s%2)
  have a : run step blank s = pair 1 (2*k+3) := at_bad h
  by_cases e : t%2=s%2
  · have g : run step blank t = unitF (2*k+3) := by
      rw [show t=s+(2*((t-s-2)/2)+2) by omega,run_add,a]
      exact (unit_cycle _ _).2
    rw [g]
    exact ⟨iff_of_true ⟨rfl,rfl,rfl,rfl⟩ e,
      iff_of_false (fun z => by cases z.1) (fun ne => ne e)⟩
  have g : run step blank t = unitM (2*k+3) := by
    rw [show t=s+(2*((t-s-1)/2)+1) by omega,run_add,a]
    exact (unit_cycle _ _).1
  rw [g]
  exact ⟨iff_of_false (fun z => by cases z.1) e,iff_of_true ⟨rfl,rfl,rfl,rfl⟩ e⟩

def ParityDense (s : ℕ → ℕ) := ∀ b, ∃ i, b<s i ∧ s i%2=b%2

theorem sparse_read (s : ℕ → ℕ) (u : ParityDense s) :
    FullNoRepeat ↔ ∀ i, ¬reading (s i) := by
  constructor
  · intro nr i a
    obtain ⟨j,b,e⟩ := (revisit _).mp ((pair_iff _).mpr (.inl a))
    exact nr _ _ b e
  intro h i j l e
  obtain ⟨k,v,_⟩ := (collision_iff l).mp e
  obtain ⟨a,b,c⟩ := u (schedule (k+1))
  exact h a ((from_phase v b).1.mpr c)

theorem sparse_write (s : ℕ → ℕ) (u : ParityDense s) :
    FullNoRepeat ↔ ∀ i, ¬writing (s i) := by
  constructor
  · intro nr i a
    obtain ⟨j,b,e⟩ := (revisit _).mp ((pair_iff _).mpr (.inr a))
    exact nr _ _ b e
  intro h i j l e
  obtain ⟨k,v,_⟩ := (collision_iff l).mp e
  obtain ⟨a,b,c⟩ := u (schedule (k+1)+1)
  have z := from_phase v (show schedule (k+1)<s a by omega)
  exact h a (z.2.mpr (by omega))

def sparseClock (i : ℕ) := 2^(i+1)+i

theorem sparseClock_ok : ParityDense sparseClock := by
  intro b
  refine ⟨b,?_⟩
  rw [sparseClock,pow_succ]
  have h : 0 < (2:ℕ)^b := by positivity
  omega

theorem gb_read : GB ↔ ∀ i, ¬reading (sparseClock i) :=
  full_equivalence.symm.trans (sparse_read _ sparseClock_ok)

theorem gb_write : GB ↔ ∀ i, ¬writing (sparseClock i) :=
  full_equivalence.symm.trans (sparse_write _ sparseClock_ok)

theorem two_step_power : GB ↔ ∀ k : ℕ, ¬reading (2^k) ∧ ¬writing (2^k) := by
  rw [pow2_test]
  simp only [pair_iff,not_or]

end New18.Motion
#print axioms New18.Motion.from_phase
#print axioms New18.Motion.gb_read
#print axioms New18.Motion.gb_write
#print axioms New18.Motion.two_step_power
