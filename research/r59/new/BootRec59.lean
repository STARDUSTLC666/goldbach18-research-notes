import Force56
/-! The erase/restore table. Checking the two 25s, and the failure at 11. -/
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000
namespace Goldbach18.Port56.Restore59
def rows : Plug
  | 6 => (some (false,true,14),some (true,true,7))
  | 7 => (some (false,false,10),some (false,true,8))
  | 8 => (some (false,false,11),some (false,true,7))
  | 10 => (some (true,false,12),some (true,true,6))
  | 11 => (some (true,false,11),some (true,false,2))
  | 12 => (some (true,false,13),some (true,true,10))
  | 13 => (some (true,false,10),some (true,true,10))
  | _ => (none,none)

abbrev tm := board rows

theorem boot : run tm (blank 5) 32=some (pair 14 2 2) := boot32 rows rfl
theorem unitAll (q : ℕ) : run tm (pair 14 1 q) 6=some (output 17 (q+1)) := unit rows q
theorem halts (n : ℕ) : step tm (output 17 n) = none := halt rows n

theorem pairStep {p q u v t : ℕ} {r : Bits} (clear : AllZero r)
    (h : Go tm t (pairTape 14 p q [false] [false,false])
      (pairTape 14 u v [false] r)) :
    run tm (pair 14 p q) t=some (pair 14 u v) := by
  have a := iterate_sound h
  rwa [view_pairTape (allZero_cons allZero_nil) (allZero_cons (allZero_cons allZero_nil)),
    view_pairTape (allZero_cons allZero_nil) clear] at a

theorem link {x y z : Config 18} {t u : ℕ} (a : run tm x t=some y)
    (b : run tm y u=some z) : run tm x (t+u)=some z := by
  rw [run_add,a]
  exact b

theorem second25 : run tm (pair 14 2 25) 198=some (pair 14 1 26) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl

theorem first25 : run tm (pair 14 25 3) 236=some (pair 14 24 4) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl

theorem second11 : run tm (pair 14 2 11) 76=some (pair 14 1 12) :=
  pairStep (allZero_cons (allZero_cons allZero_nil)) rfl

theorem stop82 : run tm (pair 14 2 11) 82=some (output 17 13) :=
  link second11 (unitAll 12)

theorem noGrowth : ¬ reaches tm (pair 14 2 11) (pair 14 13 2) := by
  rintro ⟨_,_,h⟩
  obtain ⟨j,e,g⟩ := Cross49.after (halts 13) stop82 h
  have w : Go tm 83 (pairTape 14 13 2 [false] [])
      (R 2 [false] (false::one 14 (false::one 3 [false]))) := rfl
  have x := iterate_sound w
  rw [view_pairTape (allZero_cons allZero_nil) allZero_nil] at x
  obtain ⟨_,f,_⟩ := Cross49.after (halts 13) g x
  omega

theorem noSpec : ¬ Spec tm 5 14 17 := by
  intro h
  exact noGrowth ((h.rules 2 11 le_rfl (by decide)).1 ⟨Nat.prime_two,by decide⟩)

end Goldbach18.Port56.Restore59
#print axioms Goldbach18.Port56.Restore59.boot
#print axioms Goldbach18.Port56.Restore59.unitAll
#print axioms Goldbach18.Port56.Restore59.halts
#print axioms Goldbach18.Port56.Restore59.second25
#print axioms Goldbach18.Port56.Restore59.first25
#print axioms Goldbach18.Port56.Restore59.stop82
#print axioms Goldbach18.Port56.Restore59.noGrowth
#print axioms Goldbach18.Port56.Restore59.noSpec
