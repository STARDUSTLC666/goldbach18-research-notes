import SeedRate57
/-! A numerical certificate for the very first ordinary update, on an
input with neither coordinate prime. -/
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 6200000
namespace Goldbach18.Seed57
open Seed56 Cross49
variable {k : ℕ} {M : Machine k} {o z : Fin k} {a b n t r : ℕ}

theorem square_cost (v : Valid M o z) (hr : r.Prime)
    (ha : 1 ≤ a) (hb : 2 ≤ b) (sum : r^2+r^2=a+b) (drop : a < r^2)
    (g : run M (pair o (r^2) (r^2)) n=some (pair o a b)) (t : ℕ) :
    r^2*t ≤ n+(r+4)*deficit k t := by
  have hi := hr.two_le
  have hq : 2 ≤ r^2 := by nlinarith
  obtain ⟨_,_,_,h⟩ := transfer v (by omega) hq ha hb sum g
  have e := hr.pow_minFac (by decide : 2≠0)
  have u : r^2/r = r := by rw [sq,Nat.mul_div_cancel _ hr.pos]
  have key := h.keys drop le_rfl
  rw [show r^2+r^2-r^2=r^2 by omega,e,u] at key
  rcases key with ⟨_,⟨f⟩⟩|⟨⟨f⟩⟩ <;> exact f.exact_cost o t

theorem square_example {M : Machine 18} {o z : Fin 18} (v : Valid M o z) :
    ∃ n, run M (pair o 274876858369 274876858369) n =
      some (pair o 274876858368 274876858370) ∧ 1312681008346 ≤ n := by
  have pr : Nat.Prime 524287 := by norm_num
  obtain ⟨n,_,g,_⟩ := equal_squares v pr
  have h := square_cost v pr (by decide) (by decide) (by decide) (by decide) g 5
  have e : deficit 18 5=117689 := by decide +kernel
  rw [e] at h
  exact ⟨n,g,by omega⟩

end Goldbach18.Seed57
#print axioms Goldbach18.Seed57.square_cost
#print axioms Goldbach18.Seed57.square_example

