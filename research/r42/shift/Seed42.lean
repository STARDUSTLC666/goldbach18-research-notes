import SeedTests42

/-! A single neighboring mark can only lead to the boot target in
one of the 152 role/side/polarity combinations. -/
set_option autoImplicit false
namespace Goldbach18.Mirror41.Shift
variable {k : ℕ} {M : Machine k}
open Seed42

theorem seed_only (s : Shift M) (hc : act M s.qC false = none)
    (links : s.familyLinks) {q : Fin k} (mem : q ∈ s.qC :: s.roles18)
    {i : ℤ} (hi : i = -1 ∨ i = 1)
    (hit : reaches M (seed q i) (pair s.qO 2 2)) :
    s.bi = false ∧ s.bj = false ∧ q = s.qL ∧ i = 1 := by
  obtain ⟨p,rfl⟩ := s.role42_exists mem
  obtain ⟨d,rfl⟩ : ∃ d : Bool, i = if d then (1 : ℤ) else -1 := by
    rcases hi with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨r,f⟩ := s.models_family hc links
  have test := tested s.bi s.bj r p d
  rw [Seed42.test,Bool.or_eq_true] at test
  rcases test with ok|checked
  · simp [allowed] at ok
    obtain ⟨⟨⟨h,g⟩,rfl⟩,rfl⟩ := ok
    exact ⟨h,g,rfl,rfl⟩
  obtain ⟨_,hw,_⟩ := s.family_turn links
  have miss := cert_sound s f hw checked
  have eq : seed (s.role42 p) (if d then 1 else -1) = encode s (start p d) := by
    cases d
    · exact seed_left (s.role42 p)
    · exact seed_right (s.role42 p)
  rw [eq] at hit
  obtain ⟨n,_,e⟩ := hit
  exact False.elim (miss n e)

end Goldbach18.Mirror41.Shift
#print axioms Goldbach18.Mirror41.Shift.seed_only
