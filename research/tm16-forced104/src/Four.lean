import Intrinsic
import Reject00
import Reject01
import Reject10
import Reject11
import Reject20
import Reject21
import Reject30
import Reject31
/-! Four disjoint fragments. The source position is fixed, the competitor
may choose a different state and a different tape for each fragment. -/
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 8000000
namespace Cut104

theorem four :
    (Both t00 0 ∧ TotalForces t00) ∧
    (Both t10 320 ∧ TotalForces t10) ∧
    (Both t20 880 ∧ TotalForces t20) ∧
    (Both t30 1810 ∧ TotalForces t30) :=
  ⟨package (z:=t00) (w:=t01) (j:=3) rfl ok0 forbid00 forbid01,
   package (z:=t10) (w:=t11) (j:=6) rfl ok1 forbid10 forbid11,
   package (z:=t20) (w:=t21) (j:=8) rfl ok2 forbid20 forbid21,
   package (z:=t30) (w:=t31) (j:=12) rfl ok3 forbid30 forbid31⟩

theorem fourSharp :
    exactSize t00 ∧ exactSize t10 ∧ exactSize t20 ∧ exactSize t30 := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩,⟨g,h⟩⟩ := four
  exact ⟨sharp a b,sharp c d,sharp e f,sharp g h⟩

theorem arbitraryGaps {n : ℕ} (le : n ≤ 16) (m : Machine n) (part : hole m)
    (a b c : Word) :
    Cost m (moves t00 ++ (a ++ (moves t10 ++ (b ++ (moves t20 ++ (c ++ moves t30)))))) 4 := by
  obtain ⟨⟨_,A⟩,⟨_,B⟩,⟨_,C⟩,⟨_,D⟩⟩ := four
  have h := liftHole le m part
  intro d w e o
  exact priceLift le m (cat (oneEdit A _ h) (cat (free _ a)
    (cat (oneEdit B _ h) (cat (free _ b) (cat (oneEdit C _ h) (cat (free _ c) (oneEdit D _ h))))))) e o

end Cut104
#print axioms Cut104.fourSharp
#print axioms Cut104.arbitraryGaps
