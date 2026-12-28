import Built68
/-! A 17-state completion of Core13_Halt. The last sweep merges two
prime inputs and restores the entry position. Its duration starts
immediately after the second D0 transition. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace TM17.Up

abbrev machine := core (built twelve)

lemma paddedBlank {k : ℕ} (s : Fin k) (l r : Bits) (hl : AllZero l) (hr : AllZero r) :
    view (R s l (false::r)) = blank s := by
  refine Prod.ext rfl ?_
  funext i
  cases i with
  | negSucc j => exact hl j
  | ofNat j =>
    cases j with
    | zero => rfl
    | succ j => exact hr j

theorem boot : run machine (blank 3) 12 = some (pair 13 2 2) := by
  have h : Go machine 12 (R 3 (zero 5 []) (zero 4 [])) (pairTape 13 2 2 [] []) := rfl
  have g := iterate_sound h
  rw [←paddedBlank (3 : Fin 17) _ _ (allZero_zero 5 allZero_nil) (allZero_zero 3 allZero_nil),
    ←view_pairTape allZero_nil allZero_nil]
  exact g

def merge (p q : ℕ) (l r : Bits) :=
  R (13 : Fin 17)
    (false::false::one (q-1) (false::false::false::one (p-1) (false::false::l)))
    (false::false::false::r)

theorem bothIn {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (l r : Bits) :
    Run1 machine (pairTape 13 p q l (false::false::false::r)) (merge p q l r) := by
  let outer := false::false::false::r
  let lhs := false::one (p-1) (false::false::l)
  let rhs := one (q+1) (false::outer)
  have a := primeSeg twelve hp l rhs
  have b : Go machine 1 (builtExit p l rhs) (seg q lhs outer) := rfl
  have d := primeSeg twelve hq lhs outer
  have e : Go machine 1 (builtExit q lhs outer) (merge p q l r) := rfl
  exact ((a.trans_run (Run.ofGo b)).trans_run d.run).trans_run (Run.ofGo e)

/-- The block retained by each prime test has length one less than
its input. Write three cells at the far right and three in the gap. -/
theorem combine (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (l r : Bits) :
    Go machine (p+q+9) (merge p q l r) (pairTape 13 (p+q) 2 (false::l) r) := by
  obtain ⟨a,rfl⟩ : ∃ a, p=a+1 := ⟨p-1,by omega⟩
  obtain ⟨b,rfl⟩ : ∃ b, q=b+1 := ⟨q-1,by omega⟩
  let lhs := false::false::l
  let rhs := false::true::true::true::false::r
  let middle := false::false::false::one a lhs
  have init : Go machine 5 (merge (a+1) (b+1) l r) (L 0 (one b middle) rhs) := rfl
  have sweepA := Go.sweepL (show act machine 0 true=some (true,false,0) from rfl)
    b middle rhs
  have fill : Go machine 4 (L 0 middle (one b rhs))
      (L 16 (one (a+1) lhs) (one (b+2) rhs)) := rfl
  have sweepQ := Go.sweepL (show act machine 16 true=some (true,false,16) from rfl)
    (a+1) lhs (one (b+2) rhs)
  have last : Go machine 1 (L 16 lhs (one (a+1) (one (b+2) rhs)))
      (pairTape 13 (a+1+(b+1)) 2 (false::l) r) := by
    unfold one
    rw [rep_add,show a+1+(b+2)=a+1+(b+1)+1 by omega]
    rfl
  exact ((((init.plus sweepA).plus fill).plus sweepQ).plus last).time (by omega)

theorem allPairs {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    reaches machine (pair 13 p q) (pair 13 (p+q) 2) := by
  have path := ((bothIn hp hq [] []).trans_run
    (Run.ofGo (combine p q hp.one_lt.le hq.one_lt.le [] []))).reaches
  rwa [view_pairTape allZero_nil (allZero_cons (allZero_cons (allZero_cons allZero_nil))),
    view_pairTape (allZero_cons allZero_nil) allZero_nil] at path

end TM17.Up
#print axioms TM17.Up.boot
#print axioms TM17.Up.bothIn
#print axioms TM17.Up.combine
#print axioms TM17.Up.allPairs
