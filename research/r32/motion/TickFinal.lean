import TickSparse
/-! Single-cell test in shrinking relative windows. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace New18.Tick
variable {t m l k : ℕ}

def signal (m : ℕ) := flash (m^4) m

lemma first_epoch (l : 3≤m) : 26≤m^4 :=
  le_trans (by decide : 26 ≤ (3:ℕ)^4) (Nat.pow_le_pow_left l _)

theorem flash_bound (h : FirstBad (2*k+4)) (lo : 26≤t) (hi : t≤m^4) :
    flash t m ↔ t ≤ schedule (k+1) := by
  rw [flash_iff lo hi]
  constructor
  · intro p
    by_contra! bad
    exact p (t+2) (by omega)
      ((collision_iff (by omega : t<t+2)).mpr ⟨k,h,bad,by omega⟩)
  intro b j lt e
  exact safe_before_O ordinary_checked lt b (by rw [at_bad h];rfl)
    ((full_repeat_iff t j).mp e)

theorem flash_absent (lo : 26≤t) (hi : t≤m^4) :
    ¬flash t m ↔ ∀ u, t≤u → bit u = true := by
  constructor
  · intro h
    by_contra! bad
    obtain ⟨u,l,b⟩ := bad
    rw [flash_iff lo hi] at h
    push Not at h
    obtain ⟨j,lt,e⟩ := h
    obtain ⟨_,f,a,_⟩ := (collision_iff lt).mp e
    have := from_unit (at_bad f) (a.trans_le l)
    simp_all
  rintro v ⟨u,l,_,z⟩
  rw [v u l] at z
  contradiction

theorem sparse_test : FullNoRepeat ↔ ∀ m, 3≤m → signal m := by
  constructor
  · intro nr m l
    exact (flash_iff (first_epoch l) le_rfl).mpr (nr _)
  intro h
  apply left_forever.mpr
  intro t
  obtain ⟨y,l,_,z⟩ := h (t+3) (by omega)
  have u : t+3≤(t+3)^4 := Nat.le_self_pow (by decide) _
  exact ⟨y,by omega,z⟩

theorem sparse_GB : GB ↔ ∀ m, 3≤m → ∃ y, m^4≤y ∧ y≤m^4+14*m+48 ∧ bit y=false :=
  full_equivalence.symm.trans sparse_test

theorem sparse_cut (h : FirstBad (2*k+4)) (l : 3≤m) :
    signal m ↔ m^4 ≤ schedule (k+1) := flash_bound h (first_epoch l) le_rfl

theorem checked_sparse (l : 3≤m) (u : m≤96711294) : signal m := by
  apply (flash_iff (first_epoch l) le_rfl).mpr
  intro j h
  exact full_never_revisited h ((Nat.pow_le_pow_left u _).trans (by decide +kernel))

theorem zero_gap (l : 3≤m) : m^4+14*m+48 < (m+1)^4 := by
  have a := Nat.pow_le_pow_left l 2
  have b := Nat.pow_le_pow_left l 3
  have c := Nat.mul_le_mul_left m l
  nlinarith only [a,b,c,l]

end New18.Tick
#print axioms New18.Tick.flash_bound
#print axioms New18.Tick.flash_absent
#print axioms New18.Tick.sparse_test
#print axioms New18.Tick.sparse_GB
#print axioms New18.Tick.sparse_cut
#print axioms New18.Tick.checked_sparse
#print axioms New18.Tick.zero_gap
