import GapJZero
import Ray17
/-! Every fixed view, including the whole right ray, eventually repeats
with a common period. No pair of complete configurations repeats. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace TM17.Gap.J

theorem commonBlock (n i : ℕ) (lt : i<58*n) :
    (pile n)[i]?=(pile (n+1))[i]? := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    by_cases early : i<58
    · let block := stack 23 (stack 31 [])
      have len : i<block.length := early
      change (block ++ pile n)[i]?=(block ++ pile (n+1))[i]?
      rw [List.getElem?_append_left len,List.getElem?_append_left len]
    obtain ⟨j,rfl⟩ : ∃ j,i=j+58 := ⟨i-58,by omega⟩
    rw [skipBlock,skipBlock]
    exact ih j (by omega)

theorem atRound (n : ℕ) :
    Ray (7+58*n) (entry 5 2 (pile n)) (entry 5 2 (pile (n+1))) := by
  refine ⟨rfl,?_⟩
  intro i lo
  cases i with
  | ofNat i => cases i <;> rfl
  | negSucc i =>
    by_cases small : i<7
    · have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    obtain ⟨j,rfl⟩ : ∃ j,i=j+7 := ⟨i-7,by omega⟩
    change (pile n)[j]?.getD false=(pile (n+1))[j]?.getD false
    rw [commonBlock n j (by omega)]

def threshold (r : ℕ) := clock ((r+193526-7+57)/58)

theorem periodicRay (r t : ℕ) (late : threshold r ≤ t) :
    ∃ x y, run zeroMachine (blank 0) t=some x ∧
      run zeroMachine (blank 0) (t+193526)=some y ∧ x≠y ∧ Ray r x y := by
  let n := (t-88)/193526
  let d := (t-88)%193526
  have dt : t=clock n+d := by
    unfold threshold clock at late
    unfold clock n d
    omega
  have bound : r+d≤7+58*n := by
    unfold threshold clock at late
    unfold n d
    omega
  obtain ⟨x,hx⟩ := zeroLive t
  obtain ⟨y,hy⟩ := zeroLive (t+193526)
  refine ⟨x,y,hx,hy,?_,?_⟩
  · intro eq
    exact zeroDistinct t (t+193526) (by omega) (by rw [hx,hy,eq])
  have dt' : t+193526=clock (n+1)+d := by unfold clock at dt ⊢; omega
  rw [dt,run_add,clockZero,Option.bind_some] at hx
  rw [dt',run_add,clockZero,Option.bind_some] at hy
  exact ((atRound n).shrink bound).after hx hy

end TM17.Gap.J
#print axioms TM17.Gap.J.atRound
#print axioms TM17.Gap.J.periodicRay
