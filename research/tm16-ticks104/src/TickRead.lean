import TickResult
/-! Each cell has one persistent right delimiter and one data bit.
The reader only sees the final tape, and does not need a time measurement. -/
set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace TM17.Three.Count.Cells
variable {n k u j t : ℕ}

theorem skipRep (n i : ℕ) (r : Bits) :
    (zero n r)[n+i]?.getD false = r[i]?.getD false := by
  induction n with
  | zero => rw [Nat.zero_add];rfl
  | succ n ih => rw [Nat.succ_add];exact ih

theorem freshBit (k j : ℕ) (r : Bits) (h : j<k) :
    (supply k r)[5*j+2]?.getD false = true := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    cases j with
    | zero => rfl
    | succ j => rw [show 5*(j+1)+2=5*j+2+5 by omega];exact ih j (by omega)

theorem counterBit (u j k : ℕ) (r : Bits) (h : j<u+k) :
    (used u (supply k r))[5*j+2]?.getD false = false ↔ j<u := by
  induction u generalizing j with
  | zero =>
    rw [used,freshBit k j r (by omega)]
    exact iff_of_false (by decide) (by omega)
  | succ u ih =>
    cases j with
    | zero => exact iff_of_true rfl (by omega)
    | succ j =>
      rw [show 5*(j+1)+2=5*j+2+5 by omega,Nat.succ_lt_succ_iff]
      exact ih j (by omega)

theorem cellBit (h : j < k) :
    (finalTape n k).2 (.ofNat (n+5+5*j))=false ↔ j<count n := by
  rw [show n+5+5*j=n+(5*j+2+1)+1+1 by omega]
  change (zero n (true::result n k []))[n+(5*j+2+1)]?.getD false = false ↔ _
  rw [skipRep]
  exact counterBit _ _ _ _ (by omega)

theorem inputBit (h : j < k) :
    (fromZero n k).2 (.ofNat (n+7+5*j))=true := by
  rw [show n+7+5*j=n+(5*j+2+4)+1 by omega]
  change (zero n (true::false::false::true::supply k []))[n+(5*j+2+4)]?.getD false = true
  rw [skipRep]
  exact freshBit _ _ _ h

def readSlots (x : Config 16) (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => readSlots x n i + if x.2 (.ofNat (n+5+5*i)) then 0 else 1

theorem readerPrefix (h : j ≤ k) :
    readSlots (finalTape n k) n j = min j (count n) := by
  induction j with
  | zero => simp [readSlots]
  | succ j ih =>
    rw [readSlots,ih (by omega)]
    have m := cellBit (n:=n) (k:=k) (j:=j) (by omega)
    by_cases e : j<count n
    · rw [m.mpr e, min_eq_left (by omega : j ≤ count n), min_eq_left (by omega : j+1 ≤ count n)]
      rfl
    · have a := Bool.eq_true_of_not_eq_false (mt m.mp e)
      rw [a,min_eq_right (by omega : count n ≤ j),min_eq_right (by omega : count n ≤ j+1)]
      rfl

theorem reading (hn : 4≤n) (h : atTime n k t) :
    ∃ z, run normalized (fromZero n k) t=some z ∧ step normalized z=none ∧
      readSlots z n k=(pairs n).length := by
  obtain ⟨le,rfl⟩ := (clock hn).mp h
  obtain ⟨a,b⟩ := outputAt hn le
  exact ⟨_,a,b,(readerPrefix (n:=n) (le_refl k)).trans (min_eq_right le)⟩

end TM17.Three.Count.Cells
#print axioms TM17.Three.Count.Cells.inputBit
#print axioms TM17.Three.Count.Cells.cellBit
#print axioms TM17.Three.Count.Cells.reading
