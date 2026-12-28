import GapJCount
import GapJWindow
/-! Starting in the public state 0. Source and changes in NOTICE.
1LD1RK_0LE0RB_0RA1LC_0LQ1RD_0LG---_1LM0RF_1LG0LH_1LH1LI_0RJ1RL_1RK1RJ_0RD1RN_1RF0RL_0LG1RB_0RB0RN_1LO0LP_0LC1LP_1RC1RO
-/
set_option autoImplicit false
namespace TM17.Gap.J

def published : Machine 17
  | 0 => (some (true,false,3),some (true,true,10))
  | 1 => (some (false,false,4),some (false,true,1))
  | 2 => (some (false,true,0),some (true,false,2))
  | 3 => (some (false,false,16),some (true,true,3))
  | 4 => (some (false,false,6),none)
  | 5 => (some (true,false,12),some (false,true,5))
  | 6 => (some (true,false,6),some (false,false,7))
  | 7 => (some (true,false,7),some (true,false,8))
  | 8 => (some (false,true,9),some (true,true,11))
  | 9 => (some (true,true,10),some (true,true,9))
  | 10 => (some (false,true,3),some (true,true,13))
  | 11 => (some (true,true,5),some (false,true,11))
  | 12 => (some (false,false,6),some (true,true,1))
  | 13 => (some (false,true,1),some (false,true,13))
  | 14 => (some (true,false,14),some (false,false,15))
  | 15 => (some (false,false,2),some (true,false,15))
  | _ => (some (true,true,2),some (true,true,14))

theorem agreement : published = zeroMachine := by
  funext i
  have e : ∀ j : Fin 17, published j=zeroMachine j := by decide +kernel
  exact e i

theorem observation :
    (∀ t, ∃ x, run published (blank 0) t = some x) ∧
    (∀ i j : ℕ, i<j → run published (blank 0) i≠run published (blank 0) j) ∧
    (∀ r t : ℕ, threshold r ≤ t →
      ∃ x y, run published (blank 0) t=some x ∧
        run published (blank 0) (t+193526)=some y ∧ x≠y ∧ Ray r x y) ∧
    (∀ n : ℕ, ∃ x, run published (blank 0) (88+193526*n)=some x ∧
      {i : ℤ | x.2 i=true}.ncard=4+56*n ∧ x.2 (-6-58*(n:ℤ))=true ∧
      ∀ i : ℤ, i< -6-58*(n:ℤ) → x.2 i=false) := by
  rw [agreement]
  exact ⟨zeroLive,zeroDistinct,periodicRay,fun n => ⟨_,clockZero n,marks n,leftmost n⟩⟩

theorem scope : Rows.BlankSpec published 0 ↔ Label.EveryEven := by
  rw [agreement]
  exact exactScope

end TM17.Gap.J
#print axioms TM17.Gap.J.agreement
#print axioms TM17.Gap.J.observation
#print axioms TM17.Gap.J.scope
