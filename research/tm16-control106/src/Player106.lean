import Control106
/-! Finite two-stack tape checked against the absolute-coordinate
definition. The shift identities adapt ZeroStart.move_l and move_r
of dukedomlyx and OpenAI Codex (see NOTICE). -/
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace R106
abbrev Bits := List Bool
def front (r : Bits) := r.headD false
def cells (l r : Bits) : Tape
  | .ofNat i => r.getD i false
  | .negSucc i => l.getD i false
def shift (l r : Bits) (w d : Bool) : Bits × Bits :=
  if d then (w::l,r.tail) else (l.tail,front l::w::r.tail)
def atHead (h : ℤ) (l r : Bits) : Tape := fun z => cells l r (z-h)

theorem after_tail (a : Bits) (i : ℕ) : a.tail.getD i false=a.getD (i+1) false := by
  cases a with
  | nil => simp
  | cons => rfl

theorem slide (l r : Bits) (w d : Bool) (i : ℤ) :
    cells (shift l r w d).1 (shift l r w d).2 i =
      if i+sign d=0 then w else cells l r (i+sign d) := by
  cases d
  · change cells l.tail (front l :: w :: r.tail) i =
      if i+(-1) = 0 then w else cells l r (i+(-1))
    cases i with
    | negSucc k =>
      rw [ite_eq_right (by omega), show Int.negSucc k + (-1) = .negSucc (k+1) by omega]
      exact after_tail _ _
    | ofNat k =>
      match k with
      | 0 =>
        rw [ite_eq_right (by decide)]
        exact List.headD_eq_getD
      | 1 => rfl
      | k+2 =>
        rw [show Int.ofNat (k+2) = ((k : Int)+2) from rfl, ite_eq_right (by omega),
          show (k : Int)+2+(-1) = (k : Int)+1 by omega]
        exact after_tail _ _
  · change cells (w::l) r.tail i = if i+1 = 0 then w else cells l r (i+1)
    cases i with
    | ofNat k =>
      rw [show Int.ofNat k = (k : Int) from rfl, ite_eq_right (by omega),
        show (k : Int) + 1 = Int.ofNat (k+1) from rfl]
      exact after_tail _ _
    | negSucc k =>
      cases k with
      | zero => rfl
      | succ k =>
        rw [ite_eq_right (by omega), show Int.negSucc (k+1) + 1 = .negSucc k by omega]
        rfl

theorem shifts (l r : Bits) (w d : Bool) (h z : ℤ) :
    atHead (h+sign d) (shift l r w d).1 (shift l r w d).2 z =
      if z=h then w else atHead h l r z := by
  unfold atHead
  rw [slide,show z-(h+sign d)+sign d=z-h by omega]
  simp only [sub_eq_zero]

theorem center (l r : Bits) (h : ℤ) : atHead h l r h=front r := by
  unfold atHead
  rw [sub_self]
  exact List.headD_eq_getD.symm

def scan (m : Machine) (l r : Bits) (i : ℕ) : ℕ → Bool
  | 0 => (m (q i) (front r)).isNone
  | n+1 => match m (q i) (front r) with
    | none => false
    | some (w,d,c) =>
      (c == q (i+1)) && scan m (shift l r w d).1 (shift l r w d).2 (i+1) n

def segment (m : Machine) (i : ℕ) (h : ℤ) (x : Tape) :=
  ∃ (p : ℕ → ℤ) (a : ℕ → Tape), p i=h ∧ a i=x ∧
    (∀ t, i ≤ t → t<1433 → ∃ b d, m (q t) (a t (p t))=some (b,d,q (t+1)) ∧
      p (t+1)=p t+sign d ∧ ∀ z, a (t+1) z=if z=p t then b else a t z) ∧
    m (q 1433) (a 1433 (p 1433))=none

theorem sound {m : Machine} (i n : ℕ) (sum : i+n=1433) (l r : Bits)
    (ok : scan m l r i n=true) (h : ℤ) : segment m i h (atHead h l r) := by
  induction n generalizing i l r h with
  | zero =>
    rw [Nat.add_zero] at sum;subst i
    refine ⟨fun _ => h,fun _ => atHead h l r,rfl,rfl,fun _ a b => by omega,?_⟩
    change m (q 1433) (atHead h l r h)=none
    rw [center]
    exact Option.isNone_iff_eq_none.mp ok
  | succ n ih =>
    rw [scan] at ok
    cases e : m (q i) (front r) with
    | none => simp [e] at ok
    | some v =>
      obtain ⟨w,d,c⟩ := v
      simp only [e,Bool.and_eq_true,beq_iff_eq] at ok
      obtain ⟨rfl,g⟩ := ok
      obtain ⟨p,a,hp,ha,run,last⟩ := ih (i+1) (by omega) _ _ g (h+sign d)
      refine ⟨fun j => if j=i then h else p j,fun j => if j=i then atHead h l r else a j,
        by simp, by simp, ?_, ?_⟩
      · intro j small large
        by_cases t : j=i
        · subst j
          simp only [ite_true,ite_eq_right (by omega : i+1≠i),hp,ha,center]
          exact ⟨w,d,e,rfl,shifts _ _ _ _ _⟩
        · simp only [ite_eq_right t,ite_eq_right (by omega : j+1≠i)]
          exact run _ (by omega) large
      · simp only [ite_eq_right (by omega : 1433≠i)]
        exact last

theorem plays {m : Machine} {l r : Bits} (h : scan m l r 0 1433=true) :
    ∃ t : Control m, t.tape 0=cells l r := by
  obtain ⟨p,a,b,c,d,e⟩ := sound _ _ rfl _ _ h 0
  refine ⟨⟨p,a,b,fun i => d i (Nat.zero_le i),e⟩,?_⟩
  change a 0=_
  rw [c]
  funext i
  simp [atHead]
end R106
#print axioms R106.plays
