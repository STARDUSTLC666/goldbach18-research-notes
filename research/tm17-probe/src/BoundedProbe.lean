import Tape68
/-! A bounded working interval with unbounded running time. Each natural
encodes a finite binary stack, low bit first, with a high guard bit.
The right stack includes the scanned cell. The guard is not a tape cell. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
namespace TM17.Probe

structure C where
  q : ℕ
  l : ℕ
  r : ℕ

abbrev Program := ℕ → ℕ
def key (c : C) := 2*c.q+c.r%2
def inside (c : C) : Bool := 0 < c.l && 1 < c.r
def shift (c : C) (a : ℕ) : C :=
  if a%4 < 2 then ⟨a/4,c.l/2,c.r/2*4+a%2*2+c.l%2⟩
  else ⟨a/4,2*c.l+a%2,c.r/2⟩

def Trial (m : Program) (b : ℕ) : ℕ → C → Prop
  | 0, c => inside c = true ∧ c.q=9 ∧ c.r%2=b
  | t+1, c => inside c = true ∧ c.q<9 ∧ m (key c)<40 ∧
      Trial m b t (shift c (m (key c)))

def start (n : ℕ) : C := ⟨1, 2^(n+2)+3*2^(n-1), 2⟩
def Gives (m : Program) (n b : ℕ) := ∃ t, Trial m b t (start n)
def Three (m : Program) := Gives m 3 0 ∧ Gives m 9 1 ∧ Gives m 5 0

def core : Program
  | 2 => 28 | 3 => 6 | 4 => 10 | 5 => 29 | 6 => 12 | 7 => 17 | 8 => 16
  | 9 => 20 | 11 => 27 | 12 => 26 | 13 => 11 | 14 => 13 | 15 => 7 | _ => 40

def Extends (m p : Program) := ∀ i, p i ≠ 40 → m i = p i
def put (p : Program) (i a j : ℕ) := if j=i then a else p j

theorem unique {m : Program} {b t u : ℕ} {c : C}
    (h : Trial m b t c) (k : Trial m b u c) : t=u := by
  induction t generalizing c u with
  | zero =>
    cases u with
    | zero => rfl
    | succ u => simp only [Trial] at h k; have := h.2.1; have := k.2.1; omega
  | succ t ih =>
    cases u with
    | zero => simp only [Trial] at h k; have := h.2.1; have := k.2.1; omega
    | succ u =>
      simp only [Trial] at h k
      exact congrArg Nat.succ (ih h.2.2.2 k.2.2.2)

/-- 0 rules out this path. 1 records a correct exit. 2 is an
inconclusive timeout. Other values designate an unassigned slot. -/
def walk (p : Program) (b : ℕ) : ℕ → C → C → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 2
  | f+1, c, v, a, k =>
    if !inside c then 0 else
    if c.q = 9 then if c.r%2 = b then 1 else 0 else
    if c.q=v.q ∧ c.l=v.l ∧ c.r=v.r then 0 else
    let z := p (key c)
    if z=40 then 3+key c else
    if a=0 then walk p b f (shift c z) c k (2*k)
    else walk p b f (shift c z) v (a-1) k

def probe (p : Program) (n b : ℕ) :=
  walk p b 1200 (start n) ⟨10,0,0⟩ 0 1
def issue (p : Program) :=
  let x := probe p 3 0
  if x=1 then
    let y := probe p 9 1
    if y=1 then probe p 5 0 else y
  else x
def closed : ℕ → Program → Bool
  | 0, p => issue p == 0
  | d+1, p =>
    let r := issue p
    if r=0 then true else if r<3 then false else
    (List.range 40).all fun a => closed d (put p (r-3) a)

end TM17.Probe
