import Clock
/-! A conditional first repetition time and an unconditional safe prefix. -/
set_option autoImplicit false
namespace New18
variable {k l i j : ℕ}

theorem clock_mono (le : k ≤ l) : clock k ≤ clock l := by
  have a := Nat.pow_le_pow_left le 4
  have b := Nat.pow_le_pow_left le 3
  have c := Nat.pow_le_pow_left le 2
  unfold clock
  omega

theorem bound_at (h : FirstBad (2*k+4)) (lt : i < j)
    (e : run step blank i = run step blank j) :
    clock k + 3 ≤ 3*i ∧ clock k + 9 ≤ 3*j := by
  obtain ⟨t,u,lo⟩ := alarm_time k h
  have a := safe_before_O ordinary_checked (t:=t) lt
  have pre : i>t := by
    by_contra no
    exact a (by omega) (by rw [u];rfl) e
  have b := (first_repeat_at_unit ordinary_checked u).2 i j lt
  have post : t+3≤j := Nat.le_of_not_lt (fun h => b h e)
  omega

theorem any_repeat (lt : i < j) (e : run step blank i = run step blank j) :
    ∃ k, 90000000 ≤ k ∧ FirstBad (2*k+4) ∧ clock k + 3 ≤ 3*i ∧ clock k + 9 ≤ 3*j := by
  have bad : ¬GB := fun gb => actual_equivalence.mpr gb i j lt e
  obtain ⟨n,h⟩ := exists_first_bad bad
  have ev := h.1
  have lo := h.2.1
  have big : 180000002 < n :=
    Nat.lt_of_not_ge (fun g => h.2.2.1 (finiteGB ev lo g))
  obtain ⟨k,rfl⟩ : ∃ k, n=2*k+4 := ⟨(n-4)/2,by omega⟩
  exact ⟨k,by omega,h,bound_at h lt e⟩

theorem repeat_lower (lt : i<j) (e : run step blank i = run step blank j) :
    87480001944000043200000360000029 ≤ i ∧ 87480001944000043200000360000031 ≤ j := by
  obtain ⟨_,le,_,a,b⟩ := any_repeat lt e
  have upper := clock_mono le
  rw [show clock 90000000 = 262440005832000129600001080000082 by decide +kernel] at upper
  omega

theorem distinct (lt : i<j) (b : j≤87480001944000043200000360000030) :
    run step blank i ≠ run step blank j :=
  fun e => by have := repeat_lower lt e; omega

theorem never_revisited (lt : i<j) (b : i≤87480001944000043200000360000028) :
    run step blank i ≠ run step blank j :=
  fun e => by have := repeat_lower lt e; omega
end New18
#print axioms New18.any_repeat
#print axioms New18.distinct
#print axioms New18.never_revisited
