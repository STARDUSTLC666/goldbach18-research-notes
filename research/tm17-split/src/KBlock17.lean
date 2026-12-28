import KTrace17
set_option autoImplicit false
namespace TM17.Split

theorem firstTen : Rows.First 7 3 := by
  refine ⟨by decide,by decide,?_⟩
  intro a b pa pb e
  have := pb.two_le
  by_contra! small
  have eq : a=8 := by omega
  exact (by decide : ¬Nat.Prime 8) (eq ▸ pa)

theorem firstTwelve : Rows.First 7 5 := by
  refine ⟨by decide,by decide,?_⟩
  intro a b pa pb e
  have := pb.two_le
  by_contra! small
  have bad : a=10 ∨ a=9 ∨ b=4 := by omega
  rcases bad with rfl|rfl|rfl
  · exact (by decide : ¬Nat.Prime 10) pa
  · exact (by decide : ¬Nat.Prime 9) pa
  · exact (by decide : ¬Nat.Prime 4) pb

theorem noTwelveEntry {y : Config 17} (row : Rows.Row pair' 12 y) :
    ¬reaches (table hook) (signal 7 3) y := by
  intro h
  have a := Rows.arrival (scanRules hook) row firstTwelve rfl
  obtain ⟨t,_,d⟩ := h.trans a
  exact missesTwelve t d

theorem noReset {base : ℕ} (le : base ≤ 10) :
    ¬Rows.Reset (table hook) pair' signal base := by
  intro r
  obtain ⟨_,f,g⟩ := r 7 3 firstTen le (by decide)
  exact noTwelveEntry g f

theorem bootButNoReset :
    (∃ x, reaches (table hook) (blank 10) x ∧ Rows.Row pair' 10 x) ∧
    ¬Rows.Reset (table hook) pair' signal 10 :=
  ⟨⟨_,⟨1143,by decide,coldBoot⟩,Rows.beginTwo pair' 10 (by decide)⟩,noReset le_rfl⟩

end TM17.Split
#print axioms TM17.Split.noTwelveEntry
#print axioms TM17.Split.noReset
#print axioms TM17.Split.bootButNoReset
