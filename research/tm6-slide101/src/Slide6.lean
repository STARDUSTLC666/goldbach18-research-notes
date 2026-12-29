import Tape6
/-!
# A six-state moving-window residue register

STARDUSTLC666 and OpenAI Codex. Uses the tape primitives of dukedomlyx's
17-state development. The wrap branch reuses L, moving the window by one
cell on every full turn. No B, C, A, N or K state is used.
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Slide6
open SixTape
abbrev S := Fin 6
abbrev Z := Zipper S
abbrev I : S := 0
abbrev L : S := 1
abbrev F : S := 2
abbrev M : S := 3
abbrev G : S := 4
abbrev H : S := 5

def prog : Rules S
  | 0,false => none
  | 0,true => some (true,true,L)
  | 1,false => some (false,true,L)
  | 1,true => some (false,true,F)
  | 2,false => some (true,false,M)
  | 2,true => some (true,true,F)
  | 3,false => some (false,true,L)
  | 3,true => some (false,false,G)
  | 4,false => some (true,false,H)
  | 4,true => some (true,false,G)
  | _,false => some (false,false,H)
  | _,true => some (false,false,I)
abbrev go := tick prog
def Run (k : ℕ) (x y : Z) := iter go x k=some y
variable {i j : S} {a b : Bool} {u v : ℕ} {x y z : Z}

theorem Run.join (h : Run u x y) (h' : Run v y z) : Run (u+v) x z :=
  followed h h'

theorem right (h : prog i a=some (b,true,j)) (l r : Bits) :
    Run 1 ⟨i,l,a::r⟩ ⟨j,b::l,r⟩ := by
  change (prog i a).map _=_
  rw [h]; rfl
theorem left (h : prog i a=some (b,false,j)) (l r : Bits) :
    Run 1 ⟨i,l,a::r⟩ (Lpos j l (b::r)) := by
  change (prog i a).map _=_
  rw [h]; rfl

theorem east (h : prog i a=some (b,true,i)) (s : ℕ) (l r : Bits) :
    Run s ⟨i,l,pad a s r⟩ ⟨i,pad b s l,r⟩ := by
  induction s generalizing l with
  | zero => rfl
  | succ s ih =>
    rw [pad_s,pad_s,Nat.add_comm s 1]
    have p := ih (b::l)
    rw [pad_append,pad_s _ s] at p
    exact (right h l _).join p

theorem west (h : prog i a=some (b,false,i)) (s : ℕ) (l r : Bits) :
    Run s (Lpos i (pad a s l) r) (Lpos i l (pad b s r)) := by
  induction s generalizing r with
  | zero => rfl
  | succ s ih =>
    rw [pad_s,pad_s,Nat.add_comm s 1]
    have p := ih (b::r)
    rw [pad_append,pad_s _ s] at p
    exact (left h _ _).join p

def ring (s b a : ℕ) (l r : Bits) : Z :=
  Lpos I l (pad false s (true::pad true b (false::pad true a r)))
def corner (s b a : ℕ) (l r : Bits) : Z :=
  Lpos M (pad true b (false::pad false s (true::l))) (true::pad true a r)

theorem approach (s b a : ℕ) (l r : Bits) :
    Run (s+b+3) (ring s b a (true::l) r) (corner s b a l r) := by
  have h₁ := right (show prog I true=some (true,true,L) from rfl) l
    (pad false s (true::pad true b (false::pad true a r)))
  have h₂ := h₁.join (east (show prog L false=some (false,true,L) from rfl) s _ _)
  have h₃ := h₂.join (right (show prog L true=some (false,true,F) from rfl) _ _)
  have h₄ := h₃.join (east (show prog F true=some (true,true,F) from rfl) b _ _)
  have h₅ := h₄.join (left (show prog F false=some (true,false,M) from rfl) _ _)
  rw [show s+b+3=1+s+1+b+1 by omega]
  exact h₅

theorem leave (s b a : ℕ) (l r : Bits) :
    Run (s+b+3) (corner s (b+1) a l r) (ring (s+1) b (a+1) l r) := by
  unfold corner
  rw [pad_s true b]
  have h₁ := left (show prog M true=some (false,false,G) from rfl)
    (pad true b (false::pad false s (true::l))) (true::pad true a r)
  have h₂ := h₁.join (west (show prog G true=some (true,false,G) from rfl) b _ _)
  have h₃ := h₂.join (left (show prog G false=some (true,false,H) from rfl) _ _)
  have h₄ := h₃.join (west (show prog H false=some (false,false,H) from rfl) s _ _)
  have h₅ := h₄.join (left (show prog H true=some (false,false,I) from rfl) _ _)
  unfold ring
  rw [show s+b+3=1+b+1+s+1 by omega,pad_s false s,pad_s true a]
  exact h₅

theorem advance (s b a : ℕ) (l r : Bits) :
    Run (2*(s+b)+7) (ring s (b+1) a (true::l) r) (ring (s+1) b (a+1) l r) := by
  rw [show 2*(s+b)+7=(s+(b+1)+3)+(s+b+3) by omega]
  exact (approach _ _ _ _ _).join (leave _ _ _ _ _)

/-- Passing L a second time shifts the ring one step to the right. -/
theorem reboot (s a : ℕ) (l r : Bits) :
    Run (a+3) (corner s 0 a l (false::r)) (corner (s+1) a 0 l r) := by
  have h₁ := right (show prog M false=some (false,true,L) from rfl)
    (pad false s (true::l)) (true::pad true a (false::r))
  have h₂ := h₁.join (right (show prog L true=some (false,true,F) from rfl) _ _)
  have h₃ := h₂.join (east (show prog F true=some (true,true,F) from rfl) a _ _)
  have h₄ := h₃.join (left (show prog F false=some (true,false,M) from rfl) _ _)
  unfold corner
  rw [show a+3=1+1+a+1 by omega,pad_s false s]
  exact h₄

theorem wrap (s a : ℕ) (l r : Bits) :
    Run (2*(s+a)+11) (ring s 0 (a+1) (true::l) (false::r))
      (ring (s+2) a 1 l r) := by
  rw [show 2*(s+a)+11=(s+0+3)+(a+1+3)+(s+1+a+3) by omega]
  exact ((approach _ _ _ _ _).join (reboot _ _ _ _)).join (leave _ _ _ _ _)
end Slide6
#print axioms Slide6.advance
#print axioms Slide6.wrap
