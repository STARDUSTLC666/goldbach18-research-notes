import EJLocal
/-! Statements directly over Fin 16 and integer tape coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace TM103.Stack
open ZeroStart TM102.EJ TM102.EJ.S

def Bounds (T : ℤ → Bool) (L R : ℕ) :=
  (∀ i, L ≤ i → T (.negSucc i)=false) ∧ (∀ i, R ≤ i → T (.ofNat i)=false)

def FiniteTape (T : ℤ → Bool) := ∃ L R, Bounds T L R

def takeLeft (T : ℤ → Bool) (L : ℕ) : Bits :=
  List.ofFn fun i : Fin L => T (.negSucc i.val)
def takeRight (T : ℤ → Bool) (R : ℕ) : Bits :=
  List.ofFn fun i : Fin R => T (.ofNat i.val)

theorem finiteRead (f : ℕ → Bool) (n i : ℕ) (h : ∀ j, n ≤ j → f j=false) :
    (List.ofFn fun j : Fin n => f j.val).getD i false=f i := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hi : i < n
  · rw [List.getElem?_eq_getElem (by simpa using hi)]
    simp
  · rw [List.getElem?_eq_none (by simp;omega),h i (by omega)]
    rfl

theorem encoded (s : Fin 16) {T : ℤ → Bool} {L R : ℕ} (h : Bounds T L R) :
    (s,T) = view ⟨name s,takeLeft T L,takeRight T R⟩ := by
  refine Prod.ext (numbered s).symm (funext fun j => ?_)
  cases j with
  | ofNat i => exact (finiteRead (fun n => T (.ofNat n)) R i h.2).symm
  | negSucc i => exact (finiteRead (fun n => T (.negSucc n)) L i h.1).symm

/-- All finite seeds, with no syntax imposed on the seed, reach one of
two growing returns. These are the actual initial state and tape model. -/
theorem noSeed {T : ℤ → Bool} (h : FiniteTape T) :
    Land (0,T) ∧ Escapes (0,T) := by
  obtain ⟨L,R,b⟩ := h
  rw [encoded 0 b]
  exact ⟨anyC _ _,arbitraryInput _ _⟩

theorem integerCutoff (s : Fin 16) {T : ℤ → Bool} {L R : ℕ} (h : Bounds T L R) (t : ℕ)
    (stop : Stops step (s,T) t) : t ≤ max 13 (5*R) := by
  rw [encoded s h] at stop
  have z := upper _ _ _ _ stop
  simpa [takeRight] using z

/-- The left input is read only at -1, -2, -3. The right bound R can
be any bound on the rightmost nonzero position plus one. -/
def integerPredict (s : Fin 16) (T : ℤ → Bool) (R : ℕ) :=
  predict (takeLeft T 3) (takeRight T R) (name s)

theorem left3 (T : ℤ → Bool) (L : ℕ) (big : 3 ≤ L) :
    (takeLeft T L).take 3=takeLeft T 3 := by
  apply List.ext_getElem
  · simp [takeLeft,min_eq_left big]
  · intro i hi hj
    simp only [takeLeft,List.getElem_take,List.getElem_ofFn]

theorem integerExact (s : Fin 16) {T : ℤ → Bool} {L R : ℕ} (h : Bounds T L R) (t : ℕ) :
    Stops step (s,T) t ↔ integerPredict s T R=some t := by
  have hh : Bounds T (L+3) R := ⟨fun i big => h.1 i (by omega),h.2⟩
  rw [encoded s hh,halting,←local3,left3 _ _ (by omega)]
  rfl

end TM103.Stack
#print axioms TM103.Stack.noSeed
#print axioms TM103.Stack.integerCutoff
#print axioms TM103.Stack.integerExact
