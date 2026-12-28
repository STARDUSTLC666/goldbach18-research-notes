import TimeWire56
import CostTransfer56
import Alternate56
/-! A clock trichotomy for all 17,280 tables. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Goldbach18.Wire56
open Port56 Port56Tail

def At (M : Machine 18) (t : ℕ) : Prop := run M (blank 5) t=some (output 17 16)
def Away (M : Machine 18) : Prop := Function.Injective (run M (blank 5))
def Case (z : Z) (M : Machine 18) :=
  if z=0 then At M 1160 else if z=1 then Away M else At M 1520

theorem early (y : Layout) (h : y.2.1=0) : At (table (wire y)) 1160 := by
  have u := change_test (meter (wire y)).asTest ((lang y).1 h)
  exact ((eight 2 (.inl rfl)).1.copy_terminal (routed _) three_tables.1 u
    (.inl rfl)).mp at1160

theorem late (y : Layout) (h : y.2.1=2) : At (table (wire y)) 1520 := by
  have u := change_test (meter (wire y)).asTest ((lang y).2.2 h)
  have e : At (board (model 6)) 1520 := by rw [same_finite];exact at1520
  exact ((eight 6 (.inr (.inr rfl))).1.copy_terminal (routed _) three_tables.2.2 u
    (.inl rfl)).mp e

theorem occurs (y : Layout) : Case y.2.1 (table (wire y)) := by
  have t := early y
  have u := escape y
  have v := late y
  rcases (show ∀ i : Z, i=0 ∨ i=1 ∨ i=2 by decide) y.2.1 with e|e|e
  · rw [e];exact t e
  · rw [e];exact u e
  rw [e];exact v e

theorem at_unique (f : Plug) {a b : ℕ} (e : At (board f) a) (w : At (board f) b) : a=b := by
  obtain ⟨_,g,_⟩ := Cross49.after (halt f 16) e w
  obtain ⟨_,h,_⟩ := Cross49.after (halt f 16) w e
  omega

theorem exclusive (f : Plug) (z z' : Z) (h : Case z (board f)) (u : Case z' (board f)) :
    z=z' := by
  have a : ¬(At (board f) 1160 ∧ At (board f) 1520) :=
    fun e => (by decide : 1160≠1520) (at_unique f e.1 e.2)
  have b : ¬(At (board f) 1160 ∧ Away (board f)) :=
    fun e => disjoint (f:=f) ⟨1160,by decide,e.1⟩ e.2
  have c : ¬(At (board f) 1520 ∧ Away (board f)) :=
    fun e => disjoint (f:=f) ⟨1520,by decide,e.1⟩ e.2
  fin_cases z <;> fin_cases z'
  · rfl
  · exact (b ⟨h,u⟩).elim
  · exact (a ⟨h,u⟩).elim
  · exact (b ⟨u,h⟩).elim
  · rfl
  · exact (c ⟨u,h⟩).elim
  · exact (a ⟨u,h⟩).elim
  · exact (c ⟨h,u⟩).elim
  · rfl

end Goldbach18.Wire56
#print axioms Goldbach18.Wire56.occurs
#print axioms Goldbach18.Wire56.exclusive
