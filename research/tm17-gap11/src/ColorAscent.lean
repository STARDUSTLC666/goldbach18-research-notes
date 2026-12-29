import AscentCore
import ColorCore
/-! R82. Which parts of the Ascent17 controller can be edited without
re-proving the trial segment? No assumption on entry or after exit. -/
set_option autoImplicit false
namespace TM17.ColorAscent
open ColorCore

def code : Code := ⟨true,true,false,false,true,true⟩
def labels : Labels 17 := ⟨16,1,3,5,6,7,8,10,11,12,13⟩
def SameTrial (m : Machine 17) :=
  ∀ s ∈ ([1,5,6,7,8,10,11,12,13,16] : List (Fin 17)), m s = Ascent.board s

theorem rules {m : Machine 17} (eq : SameTrial m) : Rules code labels m := by
  constructor <;> unfold act <;> rw [eq _ (by decide)] <;> rfl

/-- Both actions in rows 0,2,3,4,9,14,15 are arbitrary. D is row 3.
The conclusion stops before executing the D transition. -/
theorem edit {m : Machine 17} (eq : SameTrial m) (e t : ℕ) (l r : Bits) :
    ∃ a, (a+1 ∣ e+t+2 ∧ a ≤ e ∧ ∀ d, a+1<d → d≤e+1 → ¬d ∣ e+t+2) ∧
      Go m (Split.trialCost e t) (Ascent.trial e t l r) (Ascent.gate (e+t+2) a l r) :=
  bounded (rules eq) e t (e+t+2) rfl l r

theorem full {m : Machine 17} (eq : SameTrial m) {n : ℕ} (hn : 2≤n) (l r : Bits) :
    Go m (Split.testTime n) (Ascent.trial (n-2) 0 l r) (Ascent.gate n (Split.mark n) l r) :=
  (test (rules eq) hn l r).2

end TM17.ColorAscent
#print axioms TM17.ColorAscent.edit
#print axioms TM17.ColorAscent.full
