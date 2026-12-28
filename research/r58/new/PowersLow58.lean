import PowersWindow58
/-! Explicit certificates checked by the Lean kernel. -/
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 32000
namespace Goldbach18.Powers58

theorem pass10 : window 10 34 := by
  apply make (S:={2,3,5}) (by decide) (by unfold fits;decide)
  intro i j lo lt hi prefixCost e
  have s : 10 - cost {2,3,5} = 0 := by decide
  rw [s] at prefixCost
  have dv : 30 ∣ j-i := (Nat.lcm_dvd (Nat.lcm_dvd (e 2 (by decide)) (e 3 (by decide))) (e 5 (by decide)))
  have z := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) dv
  have eq : j = i+30 := by omega
  subst j
  have bound : i ≤ 4 := by omega
  interval_cases i ; decide +kernel

theorem pass12 : window 12 64 := by
  apply make (S:={3,4,5}) (by decide) (by unfold fits;decide)
  intro i j lo lt hi prefixCost e
  have s : 12 - cost {3,4,5} = 0 := by decide
  rw [s] at prefixCost
  have dv : 60 ∣ j-i := (Nat.lcm_dvd (Nat.lcm_dvd (e 3 (by decide)) (e 4 (by decide))) (e 5 (by decide)))
  have z := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) dv
  have eq : j = i+60 := by omega
  subst j
  have bound : i ≤ 4 := by omega
  interval_cases i ; decide +kernel

theorem pass14 : window 14 90 := by
  apply make (S:={3,4,7}) (by decide) (by unfold fits;decide)
  intro i j lo lt hi prefixCost e
  have s : 14 - cost {3,4,7} = 0 := by decide
  rw [s] at prefixCost
  have dv : 84 ∣ j-i := (Nat.lcm_dvd (Nat.lcm_dvd (e 3 (by decide)) (e 4 (by decide))) (e 7 (by decide)))
  have z := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) dv
  have eq : j = i+84 := by omega
  subst j
  have bound : i ≤ 6 := by omega
  interval_cases i <;> decide +kernel

theorem pass15 : window 15 108 := by
  apply make (S:={3,5,7}) (by decide) (by unfold fits;decide)
  intro i j lo lt hi prefixCost e
  have s : 15 - cost {3,5,7} = 0 := by decide
  rw [s] at prefixCost
  have dv : 105 ∣ j-i := (Nat.lcm_dvd (Nat.lcm_dvd (e 3 (by decide)) (e 5 (by decide))) (e 7 (by decide)))
  have z := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) dv
  omega

theorem pass16 : window 16 144 := by
  apply make (S:={4,5,7}) (by decide) (by unfold fits;decide)
  intro i j lo lt hi prefixCost e
  have s : 16 - cost {4,5,7} = 0 := by decide
  rw [s] at prefixCost
  have dv : 140 ∣ j-i := (Nat.lcm_dvd (Nat.lcm_dvd (e 4 (by decide)) (e 5 (by decide))) (e 7 (by decide)))
  have z := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) dv
  have eq : j = i+140 := by omega
  subst j
  have bound : i ≤ 4 := by omega
  interval_cases i ; decide +kernel

theorem pass17 : window 17 214 := by
  apply make (S:={2,3,5,7}) (by decide) (by unfold fits;decide)
  intro i j lo lt hi prefixCost e
  have s : 17 - cost {2,3,5,7} = 0 := by decide
  rw [s] at prefixCost
  have dv : 210 ∣ j-i := (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (e 2 (by decide)) (e 3 (by decide))) (e 5 (by decide))) (e 7 (by decide)))
  have z := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) dv
  have eq : j = i+210 := by omega
  subst j
  have bound : i ≤ 4 := by omega
  interval_cases i ; decide +kernel

theorem pass19 : window 19 424 := by
  apply make (S:={3,4,5,7}) (by decide) (by unfold fits;decide)
  intro i j lo lt hi prefixCost e
  have s : 19 - cost {3,4,5,7} = 0 := by decide
  rw [s] at prefixCost
  have dv : 420 ∣ j-i := (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (e 3 (by decide)) (e 4 (by decide))) (e 5 (by decide))) (e 7 (by decide)))
  have z := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) dv
  have eq : j = i+420 := by omega
  subst j
  have bound : i ≤ 4 := by omega
  interval_cases i ; decide +kernel

theorem pass22 : window 22 426 := by
  apply make (S:={3,4,5,7}) (by decide) (by unfold fits;decide)
  intro i j lo lt hi prefixCost e
  have s : 22 - cost {3,4,5,7} = 3 := by decide
  rw [s] at prefixCost
  have dv : 420 ∣ j-i := (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (e 3 (by decide)) (e 4 (by decide))) (e 5 (by decide))) (e 7 (by decide)))
  have z := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) dv
  have eq : j = i+420 := by omega
  subst j
  have bound : i ≤ 6 := by omega
  have key : i = 6 := by omega
  subst i
  decide +kernel

end Goldbach18.Powers58
#print axioms Goldbach18.Powers58.pass10
#print axioms Goldbach18.Powers58.pass12
#print axioms Goldbach18.Powers58.pass14
#print axioms Goldbach18.Powers58.pass15
#print axioms Goldbach18.Powers58.pass16
#print axioms Goldbach18.Powers58.pass17
#print axioms Goldbach18.Powers58.pass19
#print axioms Goldbach18.Powers58.pass22
