import MoveParity
/-! A single two-step read or write at an even time separates the
two possible residues of the least failure, if that failure has occurred. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace New18.Motion
open Tick
variable {t k : ℕ}

theorem read_exact (t : ℕ) :
    reading t ↔ ∃ k, FirstBad (2*k+4) ∧ schedule (k+1)<t ∧ (2*k+4)%4=2*(t%2) := by
  constructor
  · intro a
    obtain ⟨k,f,l⟩ := (alarm_iff t).mp ((pair_iff _).mpr (.inl a))
    have := (from_phase f l).1.mp a
    have := bad_parity f
    exact ⟨k,f,l,by omega⟩
  rintro ⟨k,f,l,m⟩
  have := bad_parity f
  exact (from_phase f l).1.mpr (by omega)

theorem write_exact (t : ℕ) :
    writing t ↔ ∃ k, FirstBad (2*k+4) ∧ schedule (k+1)<t ∧ (2*k+4)%4≠2*(t%2) := by
  constructor
  · intro a
    obtain ⟨k,f,l⟩ := (alarm_iff t).mp ((pair_iff _).mpr (.inr a))
    have := (from_phase f l).2.mp a
    have := bad_parity f
    exact ⟨k,f,l,by omega⟩
  rintro ⟨k,f,l,m⟩
  have := bad_parity f
  exact (from_phase f l).2.mpr (by omega)

theorem read_power :
    (∃ a : ℕ, reading (2^(a+1))) ↔ ∃ n, FirstBad n ∧ n%4=0 := by
  simp only [read_exact]
  constructor
  · rintro ⟨a,k,f,_,m⟩
    rw [pow_succ] at m
    exact ⟨_,f,by omega⟩
  rintro ⟨n,f,m⟩
  have := f.2.1
  obtain ⟨k,rfl⟩ : ∃ k, n=2*k+4 := ⟨(n-4)/2,by omega⟩
  refine ⟨schedule (k+1),k,f,Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)),?_⟩
  rw [pow_succ]
  omega

theorem write_power :
    (∃ a : ℕ, writing (2^(a+1))) ↔ ∃ n, FirstBad n ∧ n%4=2 := by
  simp only [write_exact]
  constructor
  · rintro ⟨a,k,f,_,m⟩
    rw [pow_succ] at m
    exact ⟨_,f,by omega⟩
  rintro ⟨n,f,m⟩
  have := f.2.1
  obtain ⟨k,rfl⟩ : ∃ k, n=2*k+4 := ⟨(n-4)/2,by omega⟩
  refine ⟨schedule (k+1),k,f,Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)),?_⟩
  rw [pow_succ]
  omega

theorem single_at (h : Prior k) :
    move (schedule (k+1)+2)=true ↔ Represents (2*k+4) := by
  rw [direction_ok,direction,run_add]
  by_cases ok : Represents (2*k+4)
  · have next : Prior (k+1) := by
      intro n l e u
      by_cases eq : n=2*k+4
      · rwa [eq]
      exact h _ (by omega) e u
    rw [show run step blank (schedule (k+1)) = pair (2*(k+1)+2) 2 from arrive next]
    exact iff_of_true rfl ok
  rw [at_bad (k:=k) ⟨by omega,by omega,ok,h⟩]
  exact iff_of_false (fun z => by cases z) ok

theorem single_scheduled :
    FullNoRepeat ↔ ∀ k, move (schedule (k+1)+2)=true := by
  rw [full_equivalence]
  constructor
  · intro h k
    exact (single_at (k:=k) (fun n _ => h n)).mpr (h _ (by omega) (by omega))
  intro v
  by_contra ng
  obtain ⟨n,f⟩ := exists_first_bad ng
  have := f.1
  have := f.2.1
  obtain ⟨k,rfl⟩ : ∃ k, n=2*k+4 := ⟨(n-4)/2,by omega⟩
  exact f.2.2.1 ((single_at (k:=k) f.2.2.2).mp (v k))
end New18.Motion
#print axioms New18.Motion.read_exact
#print axioms New18.Motion.write_exact
#print axioms New18.Motion.read_power
#print axioms New18.Motion.write_power
#print axioms New18.Motion.single_scheduled
