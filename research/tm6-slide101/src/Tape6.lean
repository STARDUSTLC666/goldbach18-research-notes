import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
/-! Tape and iteration primitives excerpted, renamed and specialized from
TmGoldbach17BlankSearch.lean by dukedomlyx and OpenAI Codex.
See the NOTICE file for exact provenance. -/
set_option autoImplicit false
namespace SixTape

section Time
variable {α : Type} {f : α → Option α} {a b c : α} {t u : Nat}

def iter (f : α → Option α) (a : α) (t : Nat) : Option α :=
  Nat.rec (motive := fun _ => Option α) (some a) (fun _ v => v.bind f) t

theorem iter_add (f : α → Option α) (a : α) (t u : Nat) :
    iter f a (t + u) = (iter f a t).bind (fun x => iter f x u) := by
  induction u with
  | zero => rw [Nat.add_zero]; cases iter f a t <;> rfl
  | succ u ih =>
    rw [Nat.add_succ]
    change (iter f a (t + u)).bind f = _
    rw [ih]
    cases iter f a t <;> rfl

def Stops (f : α → Option α) (a : α) (t : Nat) :=
  ∃ b, iter f a t = some b ∧ f b = none

def Path (f : α → Option α) (a b : α) := ∃ t, iter f a t = some b

theorem followed (h : iter f a t = some b) (k : iter f b u = some c) :
    iter f a (t + u) = some c := by
  rw [iter_add, h]
  exact k

end Time
end SixTape

namespace SixTape

abbrev Bits := List Bool
abbrev Instr (σ : Type) := Bool × Bool × σ
abbrev Rules (σ : Type) := σ → Bool → Option (Instr σ)
def front (a : Bits) := a.headD false

structure Zipper (σ : Type) where
  state : σ
  back : Bits
  fore : Bits

section Sim
variable {σ : Type}

def swing (l r : Bits) (act : Instr σ) : Zipper σ :=
  if act.2.1 then ⟨act.2.2,act.1 :: l,r.tail⟩
  else ⟨act.2.2,l.tail,front l :: act.1 :: r.tail⟩

def tick (m : Rules σ) (c : Zipper σ) :=
  (m c.state (front c.fore)).map (swing c.back c.fore)

def cells (l r : Bits) : Int → Bool
  | .ofNat j => r.getD j false
  | .negSucc j => l.getD j false

theorem after_tail (a : Bits) (i : Nat) :
    a.tail.getD i false = a.getD (i+1) false := by
  cases a with
  | nil => simp
  | cons => rfl

theorem move_r (l r : Bits) (w : Bool) (i : Int) :
    cells (w::l) r.tail i = if i+1 = 0 then w else cells l r (i+1) := by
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

theorem move_l (l r : Bits) (w : Bool) (i : Int) :
    cells l.tail (front l :: w :: r.tail) i =
      if i+(-1) = 0 then w else cells l r (i+(-1)) := by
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
        show (k : Int) + 2 + (-1) = (k : Int) + 1 by omega]
      exact after_tail _ _

end Sim
end SixTape

namespace SixTape

section

def Lpos {σ : Type} (s : σ) (l r : Bits) : Zipper σ := ⟨s,l.tail,front l :: r⟩

def pad (v : Bool) (n : Nat) (r : Bits) : Bits := List.replicate n v ++ r

theorem pad_s (v : Bool) (n : Nat) (r : Bits) : pad v (n+1) r = v :: pad v n r := by
  simp [pad, List.replicate_succ]

theorem pad_append (v : Bool) (n : Nat) (r : Bits) : pad v n (v::r) = pad v (n+1) r := by
  induction n with
  | zero => rfl
  | succ k ih => rw [pad_s,ih,←pad_s]

theorem pad_merge (v : Bool) (k m : Nat) (r : Bits) :
    pad v k (pad v m r) = pad v (k+m) r := by
  induction k with
  | zero => rw [Nat.zero_add]; rfl
  | succ k ih => rw [pad_s,ih,←pad_s,Nat.succ_add]

end
end SixTape
