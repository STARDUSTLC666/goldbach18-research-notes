import EJMachine
/-! The row projection has a 45-cycle. The entire configuration never repeats. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace TM102.EJ
open ZeroStart

def LeftBound (x : Frame) (b : ℕ) := ∀ i, b ≤ i → x.2 (.negSucc i) = false

theorem rowBound (n : ℕ) (l : Bits) : ∃ b, LeftBound (row n l) b := by
  let t := (point (n-2) 2 l []).back
  refine ⟨t.length,?_⟩
  intro j hj
  change t.getD j false = false
  simp [List.getD,List.getElem?_eq_none hj]

theorem leftStep {x y : Frame} {b : ℕ} (h : LeftBound x b)
    (e : step x = some y) : LeftBound y (b+1) := by
  let a := if x.2 0 then (machine x.1).2 else (machine x.1).1
  change a.map _ = some y at e
  cases ha : a with
  | none => rw [ha] at e;contradiction
  | some v =>
    rw [ha] at e
    rcases v with ⟨w,d,q⟩
    cases d <;> (rw [Option.map_some] at e; injection e with eq; subst y)
    · intro j hj
      change (if Int.negSucc j + (-1) = 0 then w else x.2 (Int.negSucc j+(-1)))=false
      rw [ite_eq_right (by omega),show Int.negSucc j+(-1) = Int.negSucc (j+1) by omega]
      exact h _ (by omega)
    · intro j hj
      change (if Int.negSucc j + 1 = 0 then w else x.2 (Int.negSucc j+1))=false
      rw [ite_eq_right (by omega),show Int.negSucc j+1 = Int.negSucc (j-1) by omega]
      exact h _ (by omega)

theorem leftTime {x y : Frame} {b t : ℕ} (h : LeftBound x b)
    (e : iter step x t = some y) : LeftBound y (b+t) := by
  induction t generalizing y with
  | zero =>
    have eq : x=y := Option.some.inj e
    exact eq ▸ h
  | succ t ih =>
    change (iter step x t).bind step = some y at e
    cases v : iter step x t with
    | none => rw [v] at e; contradiction
    | some z =>
      rw [v] at e
      exact leftStep (ih v) e

theorem repeatBound {x z : Frame} {b t u : ℕ} (h : LeftBound x b) (lt : t < u)
    (p : iter step x t=some z) (q : iter step x u=some z) :
    ∀ (i : ℕ) (y : Frame), iter step x i=some y → LeftBound y (b+u) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro y a
    by_cases e : i < u
    · intro j hj
      exact leftTime h a j (by omega)
    rw [show i=u+(i-u) by omega,iter_add,q] at a
    exact ih (t+(i-u)) (by omega) y (by rw [iter_add,p];exact a)

theorem padAt (n i : ℕ) (l : Bits) :
    (pad true n l).getD (n+i) false = l.getD i false := by
  induction n with
  | zero => rw [Nat.zero_add];rfl
  | succ n ih =>
    rw [pad_s,show n+1+i=n+i+1 by omega]
    exact ih

theorem rowAt (c : ℕ) (hc : 5 ≤ c) (l : Bits) (i : ℕ) :
    (row c l).2 (.negSucc (c+i)) = l.getD i false := by
  change (pad true (c-2-2+1) (false::false::false::l)).getD (c+i) false=l.getD i false
  rw [show c+i=c-2-2+1+(i+3) by omega,padAt]
  rfl

theorem blockAt (w : ℕ) (l : Bits) (i : ℕ) :
    (block w l).getD (w+1+i) false = l.getD i false := by
  unfold block
  rw [show w+1+i=w+(i+1) by omega,padAt]
  rfl

/-- A return path which adds a nonempty block to any history. -/
def Lap (c w : ℕ) := ∀ l, ZeroStart.Path step (row c l) (row c (block w l))

theorem laps {c w : ℕ} (pos : 0 < w) (lap : Lap c w) (l : Bits) (k : ℕ) :
    ∃ r, ZeroStart.Path step (row c l) (row c r) ∧ r.getD ((w+1)*k) false = true := by
  induction k with
  | zero =>
    refine ⟨_,lap l,?_⟩
    rw [Nat.mul_zero]
    cases w with
    | zero => omega
    | succ w => unfold block;rw [pad_s];rfl
  | succ k ih =>
    obtain ⟨r,run,last⟩ := ih
    refine ⟨_,run.trans (lap r),?_⟩
    rw [Nat.mul_succ,Nat.add_comm,blockAt,last]

def Escapes (x : Frame) :=
  (∀ t, ¬Stops step x t) ∧
  (∀ (t u : ℕ) (z : Frame), t < u → iter step x t = some z → iter step x u ≠ some z)

/-- Applied at any visit to row c. This rules out a repeated full
configuration even if it were to occur strictly before the visit. -/
theorem escape {c w : ℕ} (hc : 5 ≤ c) (pos : 0 < w) (lap : Lap c w)
    {x : Frame} {b : ℕ} {l : Bits} (h : LeftBound x b)
    (run : ZeroStart.Path step x (row c l)) : Escapes x := by
  have far (m : ℕ) : ∃ y, ZeroStart.Path step x y ∧ ¬LeftBound y m := by
    obtain ⟨r,p,last⟩ := laps pos lap l m
    refine ⟨_,run.trans p,?_⟩
    intro bound
    have ge : m ≤ (w+1)*m := by rw [Nat.succ_mul];omega
    have e := bound (c+(w+1)*m) (by omega)
    rw [rowAt c hc,last] at e
    contradiction
  constructor
  · intro t stop
    obtain ⟨_,⟨s,arrive⟩,exceed⟩ := far (b+t)
    have le := (stop_split arrive stop).1
    exact exceed (fun j hj => leftTime h arrive j (by omega))
  · intro t u z lt p q
    obtain ⟨y,⟨s,arrive⟩,exceed⟩ := far (b+u)
    exact exceed (repeatBound h lt p q s y arrive)

theorem allRows {n : ℕ} (h : Valid n) (l : Bits) : Escapes (row n l) := by
  obtain ⟨b,bound⟩ := rowBound n l
  obtain ⟨r,p⟩ := absorbed h l
  exact escape (c:=10) (w:=88) (by omega) (by omega) oneLap bound p

theorem fullBlank : Escapes blank :=
  escape (c:=10) (w:=88) (by omega) (by omega) oneLap (b:=0) (fun _ _ => rfl) blankTen

end TM102.EJ
#print axioms TM102.EJ.allRows
#print axioms TM102.EJ.fullBlank
