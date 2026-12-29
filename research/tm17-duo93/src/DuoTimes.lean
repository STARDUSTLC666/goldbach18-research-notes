import DuoRow
/-! Exact times for two complete consecutive rows.
The arithmetic is evaluated by the kernel on the symbolic paths. -/
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 12000
namespace TM17.Duo.Example
open Split (testTime)

private theorem follow {n t m : ℕ} {a b : Tape 17}
    (start : run table (seed 98) n = some (view a))
    (path : Go table t a b) (eq : m=n+t) :
    run table (seed 98) m = some (view b) := by
  rw [eq,run_add,start]
  exact iterate_sound path

private theorem factor100 : Factor (79+19+2) 19 19 :=
  ⟨by decide,by decide,by intros;omega⟩
private theorem factor102 : Factor (97+3+2) 3 2 := by
  refine ⟨by decide,by decide,?_⟩
  intro d lo hi
  rw [show d=4 by omega]
  decide

theorem at96 : run table (seed 98) 206 =
    some (view (point 96 2 [] (zero 4 []))) := start (by decide) 4

theorem at95 : run table (seed 98) 157111 =
    some (view (point 95 3 [] (zero 4 []))) := by
  exact follow at96 (failLeft (p:=96) (by decide) (by decide) 2 [] (zero 4 [])) (by decide +kernel)

theorem at94 : run table (seed 98) 493934 =
    some (view (point 94 4 [] (zero 4 []))) := by
  exact follow at95 (failLeft (p:=95) (by decide) (by decide) 3 [] (zero 4 [])) (by decide +kernel)

theorem at93 : run table (seed 98) 641429 =
    some (view (point 93 5 [] (zero 4 []))) := by
  exact follow at94 (failLeft (p:=94) (by decide) (by decide) 4 [] (zero 4 [])) (by decide +kernel)

theorem at92 : run table (seed 98) 872172 =
    some (view (point 92 6 [] (zero 4 []))) := by
  exact follow at93 (failLeft (p:=93) (by decide) (by decide) 5 [] (zero 4 [])) (by decide +kernel)

theorem at91 : run table (seed 98) 1010641 =
    some (view (point 91 7 [] (zero 4 []))) := by
  exact follow at92 (failLeft (p:=92) (by decide) (by decide) 6 [] (zero 4 [])) (by decide +kernel)

theorem at90 : run table (seed 98) 1346084 =
    some (view (point 90 8 [] (zero 4 []))) := by
  exact follow at91 (failLeft (p:=91) (by decide) (by decide) 7 [] (zero 4 [])) (by decide +kernel)

theorem at89 : run table (seed 98) 1475903 =
    some (view (point 89 9 [] (zero 4 []))) := by
  exact follow at90 (failLeft (p:=90) (by decide) (by decide) 8 [] (zero 4 [])) (by decide +kernel)

theorem at88 : run table (seed 98) 1883168 =
    some (view (point 88 10 [] (zero 4 []))) := by
  exact follow at89 (failRight (p:=89) (q:=9) (by decide) (by decide) (by decide) [] (zero 4 [])) (by decide +kernel)

theorem at87 : run table (seed 98) 2004705 =
    some (view (point 87 11 [] (zero 4 []))) := by
  exact follow at88 (failLeft (p:=88) (by decide) (by decide) 10 [] (zero 4 [])) (by decide +kernel)

theorem at86 : run table (seed 98) 2194462 =
    some (view (point 86 12 [] (zero 4 []))) := by
  exact follow at87 (failLeft (p:=87) (by decide) (by decide) 11 [] (zero 4 [])) (by decide +kernel)

theorem at85 : run table (seed 98) 2308077 =
    some (view (point 85 13 [] (zero 4 []))) := by
  exact follow at86 (failLeft (p:=86) (by decide) (by decide) 12 [] (zero 4 [])) (by decide +kernel)

theorem at84 : run table (seed 98) 2551192 =
    some (view (point 84 14 [] (zero 4 []))) := by
  exact follow at85 (failLeft (p:=85) (by decide) (by decide) 13 [] (zero 4 [])) (by decide +kernel)

theorem at83 : run table (seed 98) 2657237 =
    some (view (point 83 15 [] (zero 4 []))) := by
  exact follow at84 (failLeft (p:=84) (by decide) (by decide) 14 [] (zero 4 [])) (by decide +kernel)

theorem at82 : run table (seed 98) 2989852 =
    some (view (point 82 16 [] (zero 4 []))) := by
  exact follow at83 (failRight (p:=83) (q:=15) (by decide) (by decide) (by decide) [] (zero 4 [])) (by decide +kernel)

theorem at81 : run table (seed 98) 3088671 =
    some (view (point 81 17 [] (zero 4 []))) := by
  exact follow at82 (failLeft (p:=82) (by decide) (by decide) 16 [] (zero 4 [])) (by decide +kernel)

theorem at80 : run table (seed 98) 3242608 =
    some (view (point 80 18 [] (zero 4 []))) := by
  exact follow at81 (failLeft (p:=81) (by decide) (by decide) 17 [] (zero 4 [])) (by decide +kernel)

theorem at79 : run table (seed 98) 3334537 =
    some (view (point 79 19 [] (zero 4 []))) := by
  exact follow at80 (failLeft (p:=80) (by decide) (by decide) 18 [] (zero 4 [])) (by decide +kernel)

theorem confirmed79 : run table (seed 98) 3625504 =
    some (view (signal 79 19 [] (zero 4 []))) := by
  exact follow at79 (both (p:=79) (q:=19) (by decide) (by decide) [] (zero 4 [])) (by decide +kernel)

theorem at99 : run table (seed 98) 3634163 =
    some (view (point 99 1 [] (zero 2 []))) := by
  exact follow at79 (riseAt (p:=79) (q:=19) (x:=19) (by decide) (by decide) (by decide) factor100 [] (zero 2 [])) (by decide +kernel)

theorem at98 : run table (seed 98) 3911406 =
    some (view (point 98 2 [] (zero 2 []))) := by
  exact follow at99 (failLeft (p:=99) (by decide) (by decide) 1 [] (zero 2 [])) (by decide +kernel)

theorem at97 : run table (seed 98) 4078113 =
    some (view (point 97 3 [] (zero 2 []))) := by
  exact follow at98 (failLeft (p:=98) (by decide) (by decide) 2 [] (zero 2 [])) (by decide +kernel)

theorem confirmed97 : run table (seed 98) 4602534 =
    some (view (signal 97 3 [] (zero 2 []))) := by
  exact follow at97 (both (p:=97) (q:=3) (by decide) (by decide) [] (zero 2 [])) (by decide +kernel)

theorem at101 : run table (seed 98) 4624137 =
    some (view (point 101 1 [] (zero 0 []))) := by
  exact follow at97 (riseAt (p:=97) (q:=3) (x:=2) (by decide) (by decide) (by decide) factor102 [] (zero 0 [])) (by decide +kernel)

def stall := entry 1 (stack 101 []) []
theorem atLoop : run table (seed 98) 5215052 = some (view stall) := by
  exact follow at101 (toRight (p:=101) (q:=1) (by decide) (by decide) [] []) (by decide +kernel)

theorem forever (k : ℕ) : run table (seed 98) (5215052+2*k) = some (view stall) := by
  induction k with
  | zero => exact atLoop
  | succ k ih =>
    exact follow ih (loopOne (stack 101 []) []) (by omega)

end TM17.Duo.Example
#print axioms TM17.Duo.Example.at89
#print axioms TM17.Duo.Example.at83
#print axioms TM17.Duo.Example.confirmed79
#print axioms TM17.Duo.Example.confirmed97
#print axioms TM17.Duo.Example.forever
