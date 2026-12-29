import Gap11
/-! R82. Closed semantics of the composite scanner for arbitrary finite lists.
For the prime scanner, the offset cannot simply be discarded. -/
set_option autoImplicit false
namespace TM17.Gap11

theorem composite_list {ns : List ℕ} (valid : ∀ n ∈ ns, 2 ≤ n) :
    (∃ t, HaltAt false (input ns) t) ↔ ∃ n ∈ ns, ¬n.Prime := by
  simp only [exact_time false valid]
  induction ns with
  | nil => simp [Event]
  | cons n ns ih =>
    simp only [List.forall_mem_cons] at valid
    have z := carry_zero valid.1
    by_cases pr : n.Prime
    · have c := z.mpr pr
      simp only [Event,c,close,beq_self_eq_true,Bool.true_beq, Bool.false_eq_true,
        ite_false,Nat.add_zero]
      rw [← show (∃ k ∈ ns, ¬k.Prime) ↔ ∃ k ∈ n::ns, ¬k.Prime by
        simp [pr, or_and_right,exists_or]]
      rw [← ih valid.2]
      constructor
      · rintro ⟨_,j,_,e⟩
        exact ⟨j,e⟩
      rintro ⟨j,e⟩
      exact ⟨_,j,rfl,e⟩
    have c : carry n 0≠0 := mt z.mp pr
    exact iff_of_true ⟨cost n 0,by simp [Event,close,c]⟩ ⟨n,by simp,pr⟩

theorem offset_example (t : ℕ) : ¬HaltAt true (input [4,3]) t := by
  rw [exact_time true (by simp : ∀ n ∈ [4,3], 2≤n)]
  simp [Event,show carry 4 0=1 from rfl,show carry 3 1=1 from rfl,close]

theorem blank_never (b : Bool) (t : ℕ) : ¬HaltAt b (blank 0) t := by
  rw [← view_vacant]
  exact exhausted (initial b) [] t

end TM17.Gap11
#print axioms TM17.Gap11.composite_list
#print axioms TM17.Gap11.offset_example
#print axioms TM17.Gap11.blank_never
