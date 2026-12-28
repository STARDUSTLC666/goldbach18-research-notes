import TailCap56
import TailRun56
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Goldbach18.Port56Tail
open Port56
variable {f : Plug} {p q a b t i j : ℕ} {P : ℕ → Prop}

/-- A bounded test for arbitrary input pairs. -/
def witnessB (p q : ℕ) :=
  (2≤p ∧ B (p+q-2)) ∨ (3≤p ∧ B (p+q-3)) ∨ (7≤p ∧ B (p+q-7))

theorem three_tests (hq : 2≤q) : possible B p q ↔ witnessB p q := by
  constructor
  · rintro ⟨a,l,e,w,y⟩
    unfold witnessB
    rcases w with rfl|rfl|rfl|w
    · exact .inl ⟨e,y⟩
    · exact .inr (.inl ⟨e,y⟩)
    · rcases y with h|h|h|h <;> unfold B <;> omega
    rcases y with h|h|h|h <;> unfold B <;> omega
  rintro (⟨a,d⟩|⟨a,d⟩|⟨a,d⟩)
  · exact ⟨2,le_rfl,a,.inl rfl,d⟩
  · exact ⟨3,by decide,a,.inr (.inl rfl),d⟩
  exact ⟨7,by decide,a,by unfold B;omega,d⟩

lemma continues_B (h : Test f B) (p0 : 4≤p) (good : p%2=0 ∨ 12≤p) : grows f p 2 := by
  by_cases t : 12≤p
  · exact pass_B h (by omega) le_rfl (by omega)
  apply accepts h le_rfl
  rw [three_tests le_rfl]
  rcases (show p=4 ∨ p=6 ∨ p=8 ∨ p=10 by omega) with rfl|rfl|rfl|rfl <;>
    unfold witnessB B <;> omega

lemma stop_small_B (h : Test f B) (hp : 4≤p) (lt : p<11) (odd : p%2=1) :
    reaches (board f) (pair 14 p 2) (output 17 11) := by
  have u : reaches (board f) (pair 14 9 2) (output 17 11) :=
    rejects h (p:=9) (by decide) le_rfl ((three_tests le_rfl).not.mpr (by unfold witnessB B;omega))
  have v : grows f 7 2 := accepts h le_rfl ((three_tests le_rfl).mpr (by unfold witnessB B;omega))
  have w : grows f 5 2 := accepts h le_rfl ((three_tests le_rfl).mpr (by unfold witnessB B;omega))
  rcases (show p=5 ∨ p=7 ∨ p=9 by omega) with rfl|rfl|rfl
  · exact w.trans (v.trans u)
  · exact v.trans u
  · exact u

end Goldbach18.Port56Tail
#print axioms Goldbach18.Port56Tail.three_tests
#print axioms Goldbach18.Port56Tail.continues_B
#print axioms Goldbach18.Port56Tail.stop_small_B
