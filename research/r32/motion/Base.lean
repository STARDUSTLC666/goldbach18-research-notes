import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

/-!
A head-relative two-sided tape. Lists on both sides are nearest cell first.
The missing entries are zeros; push drops only trailing zeros. R starts on blank.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace New18
inductive State where
 | A | B | C | D | E | F | G | H | I | J | K | L | M | N | O | P | Q | R
 deriving DecidableEq, Repr

def action : State → Bool → Bool × Bool × State
 | .A, false => (true,true,.A)
 | .A, true => (true,true,.K)
 | .B, false => (false,true,.B)
 | .B, true => (true,false,.M)
 | .C, false => (true,false,.P)
 | .C, true => (true,true,.C)
 | .D, false => (false,true,.O)
 | .D, true => (true,false,.Q)
 | .E, false => (false,true,.J)
 | .E, true => (true,false,.E)
 | .F, false => (false,false,.M)
 | .F, true => (false,true,.F)
 | .G, false => (false,false,.G)
 | .G, true => (true,false,.H)
 | .H, false => (false,false,.H)
 | .H, true => (false,false,.I)
 | .I, false => (false,true,.A)
 | .I, true => (true,true,.L)
 | .J, false => (true,true,.M)
 | .J, true => (false,true,.O)
 | .K, false => (true,true,.N)
 | .K, true => (true,true,.D)
 | .L, false => (false,true,.L)
 | .L, true => (true,true,.B)
 | .M, false => (true,false,.G)
 | .M, true => (true,true,.F)
 | .N, false => (false,true,.N)
 | .N, true => (false,true,.F)
 | .O, false => (false,true,.C)
 | .O, true => (true,true,.M)
 | .P, false => (true,false,.P)
 | .P, true => (false,false,.R)
 | .Q, false => (false,false,.D)
 | .Q, true => (true,false,.Q)
 | .R, false => (true,true,.E)
 | .R, true => (true,false,.R)

structure Conf where
 s : State
 l : List Bool
 h : Bool
 r : List Bool
 deriving DecidableEq, Repr

def blank : Conf := ⟨.R,[],false,[]⟩
def push (b : Bool) (l : List Bool) :=
  if b then true::l else if l.isEmpty then [] else false::l

def step (x : Conf) : Conf :=
 let (v,r,t) := action x.s x.h
 if r then ⟨t,push v x.l,x.r.headD false,x.r.tail⟩
 else ⟨t,x.l.tail,x.l.headD false,push v x.r⟩

def run {α : Type} (f : α → α) (x : α) : ℕ → α
 | 0 => x
 | t+1 => f (run f x t)

theorem run_add {α : Type} (f : α → α) (x : α) (m n : ℕ) :
    run f x (m+n) = run f (run f x m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [←Nat.add_assoc,run,ih,run]

def Visit (f : Conf → Conf) (x y : Conf) := ∃ t, run f x t = y
def Later (f : Conf → Conf) (x y : Conf) := ∃ t, 0<t ∧ run f x t = y

abbrev Tape := List Bool
def w (k : ℕ) : Tape := List.replicate k true
def z (k : ℕ) : Tape := List.replicate k false
def norm (l : Tape) := l.foldr push []
def R (s : State) (l r : Tape) : Conf := ⟨s,norm l,r.headD false,norm r.tail⟩
def L (s : State) (l r : Tape) : Conf := ⟨s,norm l.tail,l.headD false,norm r⟩
abbrev Go := Visit step
abbrev Pos := Later step
def entry (l r : Tape) (n : ℕ) := R .O (false::l) (w (n+1) ++ false::r)
def trial (l r : Tape) (t d : ℕ) := R .F (z d ++ w (t+2) ++ false::l) (false::r)
def inner (l r : Tape) (u s a b : ℕ) :=
  L .I (w u ++ false::l) (z s ++ [true] ++ z b ++ w (a+1) ++ false::r)
def finish (l r : Tape) (k b : ℕ) := R .D (w k ++ false::l) (w b ++ false::r)
def InitLaw := ∀ (l r : Tape) (n : ℕ), 2 ≤ n → Pos (entry l r n) (trial l r 0 (n-1))
def StartLaw := ∀ (l r : Tape) (t b : ℕ), Go (trial l r t (b+1)) (inner l r t 1 0 b)
def IterLaw := ∀ (l r : Tape) (u s a b : ℕ), 1 ≤ s →
  Go (inner l r (u+1) s a b)
    (if b = 0 then inner l r u (s+1) 0 a else inner l r u (s+1) (a+1) (b-1))
def EndLaw := ∀ (l r : Tape) (t a b : ℕ), Go (inner l r 0 (t+1) a b)
  (if b = 0 then finish l r (t+3) a else trial l r (t+1) (a+b))
def BlockLaw := ∀ (l r : Tape) (n : ℕ), 2 ≤ n →
  (n.Prime → Pos (entry l r n) (finish l r (n+1) 0)) ∧
  (¬n.Prime → ∃ k b : ℕ, k+b=n ∧ Pos (entry l r n) (finish l r k (b+1)))

def pair (p q : ℕ) : Conf := ⟨.O,[],true,w p ++ false::w (q+1)⟩
def Ordinary : Prop :=
  (∀ p q : ℕ, 2≤p → 2≤q → ¬(p.Prime ∧ q.Prime) → Pos (pair p q) (pair (p-1) (q+1))) ∧
  (∀ p q : ℕ, p.Prime → q.Prime → Pos (pair p q) (pair (p+q) 2))
theorem chain {x y v : Conf} (a : Go x y) (b : Go y v) : Go x v := by
  obtain ⟨t,h⟩ := a
  obtain ⟨u,g⟩ := b
  exact ⟨t+u, by rw [run_add,h,g]⟩
theorem onward {x y v : Conf} (a : Pos x y) (b : Go y v) : Pos x v := by
  obtain ⟨t,ht,h⟩ := a
  obtain ⟨u,g⟩ := b
  exact ⟨t+u,by omega, by rw [run_add,h,g]⟩
theorem weaken {x y : Conf} (a : Pos x y) : Go x y := by
  obtain ⟨t,_,h⟩ := a
  exact ⟨t,h⟩
theorem stay (x : Conf) : Go x x := ⟨0,rfl⟩
theorem walk (x : Conf) : Go x (step x) := ⟨1,rfl⟩
theorem move (x : Conf) : Pos x (step x) := ⟨1,by decide,rfl⟩
theorem w0 : w 0 = [] := rfl
theorem z0 : z 0 = [] := rfl
theorem ws (n : ℕ) : w (n+1) = true :: w n := rfl
theorem zs (n : ℕ) : z (n+1) = false :: z n := rfl
theorem wback (n : ℕ) (l : Tape) : w n ++ true::l = w (n+1) ++ l := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons true) ih
theorem zback (n : ℕ) (l : Tape) : z n ++ false::l = z (n+1) ++ l := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons false) ih
theorem nh (l : Tape) : (norm l).headD false = l.headD false := by
  cases l with
  | nil => rfl
  | cons b t => change (push b (norm t)).headD false = b
                cases b <;> cases norm t <;> rfl
theorem nt (l : Tape) : (norm l).tail = norm l.tail := by
  cases l with
  | nil => rfl
  | cons b t => change (push b (norm t)).tail = norm t
                cases b <;> cases norm t <;> rfl
theorem rstep {s t : State} {a b : Bool} (h : action s a = (b,true,t)) (l r : Tape) :
    step (R s l (a::r)) = R t (b::l) r := by
  simp only [step,R,List.headD_cons,List.tail_cons,h,nh,nt]; rfl
theorem lstep {s t : State} {a b : Bool} (h : action s a = (b,false,t)) (l r : Tape) :
    step (L s (a::l) r) = L t l (b::r) := by
  simp only [step,L,List.headD_cons,List.tail_cons,h,nh,nt]; rfl
theorem flipR (s : State) (a : Bool) (l r : Tape) : R s l (a::r) = L s (a::l) r := rfl
theorem flipL (s : State) (a : Bool) (l r : Tape) : L s (a::l) r = R s l (a::r) := rfl
end New18
