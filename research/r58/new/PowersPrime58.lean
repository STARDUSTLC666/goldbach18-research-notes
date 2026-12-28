import Mathlib
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 36000
namespace Goldbach18.Powers58

theorem large23 : Nat.Prime 12252263 := by norm_num
theorem large29 : Nat.Prime 12252269 := by norm_num
theorem large31 : Nat.Prime 12252271 := by norm_num
theorem not37 : ¬Nat.Prime 12252277 := by
  intro h
  have g := (Nat.dvd_prime h).mp (by decide : 61 ∣ 12252277)
  omega

end Goldbach18.Powers58
#print axioms Goldbach18.Powers58.large23
#print axioms Goldbach18.Powers58.large29
#print axioms Goldbach18.Powers58.large31
#print axioms Goldbach18.Powers58.not37
