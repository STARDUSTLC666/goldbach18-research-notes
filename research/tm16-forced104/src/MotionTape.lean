import MotionRules
import TmGoldbach17BlankSearch
/-! Read constraints derived solely from the observed writes and moves.
The compared input can be any bi-infinite tape, including infinite support. -/
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000
namespace Cut104
open ZeroStart
variable {σ : Type} {n : ℕ}

def shift {α : Type} (x : ℤ → α) (w : α) (d : Bool) (i : ℤ) :=
  let j := i + (if d then 1 else -1)
  if j=0 then w else x j

def follows (z : Sample) (m : Rules σ) (s : σ) (x : ℤ → Bool) (i : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 =>
    match m s (x 0) with
    | none => false
    | some (w,d,u) =>
      (w == writeBit z i) && (d == direction z i) &&
        follows z m u (shift x w d) (i+1) k

def Emits (z : Sample) (m : Rules σ) (s : σ) (x : ℤ → Bool) : Prop :=
  follows z m s x 16 z.size = true

abbrev Hints := List (Option Bool)
def next (l r : Hints) (w d : Bool) : Hints × Hints :=
  if d then (some w :: l,r.tail) else (l.tail,l.headD none :: some w :: r.tail)

def test (z : Sample) (l r : Hints) (i : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 =>
    let y := next l r (writeBit z i) (direction z i)
    (!known z i || (r.headD none == some (readBit z i))) && test z y.1 y.2 (i+1) k

def atCell (l r : Hints) : Int → Option Bool
  | .ofNat j => r.getD j none
  | .negSucc j => l.getD j none

theorem after_drop (a : Hints) (i : Nat) :
    a.tail.getD i none = a.getD (i+1) none := by
  cases a with
  | nil => simp
  | cons => rfl

theorem hint_r (l r : Hints) (w : Option Bool) (i : Int) :
    atCell (w::l) r.tail i = if i+1 = 0 then w else atCell l r (i+1) := by
  cases i with
  | ofNat k =>
    rw [show Int.ofNat k = (k : Int) from rfl, ite_eq_right (by omega),
      show (k : Int) + 1 = Int.ofNat (k+1) from rfl]
    exact after_drop _ _
  | negSucc k =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [ite_eq_right (by omega), show Int.negSucc (k+1) + 1 = .negSucc k by omega]
      rfl

theorem hint_l (l r : Hints) (w : Option Bool) (i : Int) :
    atCell l.tail (l.headD none :: w :: r.tail) i =
      if i+(-1) = 0 then w else atCell l r (i+(-1)) := by
  cases i with
  | negSucc k =>
    rw [ite_eq_right (by omega), show Int.negSucc k + (-1) = .negSucc (k+1) by omega]
    exact after_drop _ _
  | ofNat k =>
    match k with
    | 0 =>
      rw [ite_eq_right (by decide)]
      exact List.headD_eq_getD
    | 1 => rfl
    | k+2 =>
      rw [show Int.ofNat (k+2) = ((k : Int)+2) from rfl, ite_eq_right (by omega),
        show (k : Int) + 2 + (-1) = (k : Int) + 1 by omega]
      exact after_drop _ _

def Covers (l r : Hints) (x : ℤ → Bool) :=
  ∀ i b, atCell l r i = some b → x i = b

theorem nextAt (l r : Hints) (w d : Bool) (i : ℤ) :
    atCell (next l r w d).1 (next l r w d).2 i = shift (atCell l r) (some w) d i := by
  cases d
  · exact hint_l l r _ i
  · exact hint_r l r _ i

theorem keep {l r : Hints} {x : ℤ → Bool} (h : Covers l r x) (w d : Bool) :
    Covers (next l r w d).1 (next l r w d).2 (shift x w d) := by
  intro i b g
  rw [nextAt] at g
  simp only [shift] at g ⊢
  by_cases e : i + (if d then (1 : ℤ) else -1) = 0
  · rw [ite_eq_left e] at g ⊢
    exact Option.some.inj g
  rw [ite_eq_right e] at g ⊢
  exact h _ _ g

theorem toSeq (z : Sample) (m : Machine n) (k i : ℕ) (s : Fin n) (x : ℤ → Bool)
    (l r : Hints) (c : Covers l r x) (h : follows z m s x i k=true)
    (g : test z l r i k=true) :
    ∃ q : ℕ → Fin n, q i=s ∧ ∀ j, i ≤ j → j < i+k → known z j=true →
      m (q j) (readBit z j)=some (writeBit z j,direction z j,q (j+1)) := by
  induction k generalizing i s x l r with
  | zero => exact ⟨fun _ => s,rfl,fun _ _ _ => by omega⟩
  | succ k ih =>
    rw [follows] at h
    cases e : m s (x 0) with
    | none => simp [e] at h
    | some a =>
      obtain ⟨w,d,u⟩ := a
      simp only [e,Bool.and_eq_true,beq_iff_eq] at h
      obtain ⟨⟨rfl,rfl⟩,run⟩ := h
      rw [test] at g
      simp only [Bool.and_eq_true] at g
      obtain ⟨q,a,b⟩ := ih (i+1) _ _ _ _ (keep c _ _) run g.2
      refine ⟨fun j => if j=i then s else q j,by simp,?_⟩
      intro j hj hi kn
      simp only [ite_eq_right (by omega : ¬ j+1=i)]
      rcases hj.eq_or_lt with same|lt
      · subst j
        have b0 : r.headD none = some (readBit z i) := by simpa [kn] using g.1
        have center : atCell l r 0 = r.headD none := List.headD_eq_getD.symm
        rw [ite_eq_left (rfl : i=i),a,←c _ _ (center.trans b0)]
        exact e
      rw [ite_eq_right (by omega : ¬ j=i)]
      exact b _ (by omega) (by omega) kn

def checkWord (z : Sample) (m : Rules σ) (x : Zipper σ) (i : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 =>
    match m x.state (front x.fore) with
    | none => false
    | some (w,d,s) =>
      (w == writeBit z i) && (d == direction z i) &&
        checkWord z m (swing x.back x.fore (w,d,s)) (i+1) k

theorem checkWord_eq (z : Sample) (m : Rules σ) (x : Zipper σ) (i k : ℕ) :
    follows z m x.state (cells x.back x.fore) i k = checkWord z m x i k := by
  induction k generalizing x i with
  | zero => rfl
  | succ k ih =>
    have center : cells x.back x.fore 0 = front x.fore := List.headD_eq_getD.symm
    rw [follows,center,checkWord]
    cases m x.state (front x.fore) with
    | none => rfl
    | some a =>
      obtain ⟨w,d,u⟩ := a
      have mv : shift (cells x.back x.fore) w d =
          cells (swing x.back x.fore (w,d,u)).back (swing x.back x.fore (w,d,u)).fore := by
        funext j
        cases d
        · exact (move_l _ _ _ _).symm
        · exact (move_r _ _ _ _).symm
      have eq : u = (swing x.back x.fore (w,d,u)).state := by cases d <;> rfl
      exact congrArg (fun a => (w == writeBit z i) && (d == direction z i) && a)
        ((congrArg₂ (fun s y => follows z m s y (i+1) k) eq mv).trans (ih _ _))

def atTime (z : Sample) (m : Rules σ) (s : σ) (t : ℕ) : Bool :=
  (iter (tick m) (seed s) t).any (fun x => checkWord z m x 16 z.size)

theorem found (z : Sample) (m : Rules σ) (s : σ) (t : ℕ) (h : atTime z m s t = true) :
    ∃ x : Zipper σ, iter (tick m) (seed s) t = some x ∧
      Emits z m x.state (cells x.back x.fore) := by
  unfold atTime at h
  cases e : iter (tick m) (seed s) t with
  | none => simp [e] at h
  | some x =>
    refine ⟨x,rfl,?_⟩
    rw [Emits,checkWord_eq]
    rw [e] at h
    exact h


end Cut104
