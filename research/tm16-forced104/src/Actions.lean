import MotionCase
/-! Words of pairs (written symbol, direction). The read symbol and
successor state are not part of the observation. -/
set_option autoImplicit false
namespace Cut104
open ZeroStart

abbrev Act := Bool × Bool
abbrev Word := List Act
variable {σ : Type} {m : Rules σ} {v w : Word}

def word (z : Sample) (i : ℕ) : ℕ → Word
  | 0 => []
  | k+1 => (writeBit z i,direction z i)::word z (i+1) k

def moves (z : Sample) := word z 16 z.size

def plays (m : Rules σ) (s : σ) (x : ℤ → Bool) : Word → Prop
  | [] => True
  | a::w => ∃ q, m s (x 0)=some (a.1,a.2,q) ∧ plays m q (shift x a.1 a.2) w

def occurs (m : Rules σ) (w : Word) := ∃ s x, plays m s x w

theorem corresponds (z : Sample) (m : Rules σ) (s : σ) (x : ℤ → Bool) (i k : ℕ) :
    plays m s x (word z i k) ↔ follows z m s x i k = true := by
  induction k generalizing s x i with
  | zero => simp [word,plays,follows]
  | succ k ih =>
    rw [word,plays,follows]
    cases e : m s (x 0) with
    | none => simp
    | some a =>
      obtain ⟨b,d,q⟩ := a
      simp only [Option.some.injEq,Prod.mk.injEq,Bool.and_eq_true,beq_iff_eq]
      constructor
      · rintro ⟨_,⟨rfl,rfl,rfl⟩,h⟩
        exact ⟨⟨rfl,rfl⟩,(ih _ _ _).mp h⟩
      · rintro ⟨⟨rfl,rfl⟩,h⟩
        exact ⟨_,⟨rfl,rfl,rfl⟩,(ih _ _ _).mpr h⟩

theorem occurs_split (a b : Word) (h : occurs m (a++b)) :
    occurs m a ∧ occurs m b := by
  suffices ∀ s x, plays m s x (a++b) → plays m s x a ∧ occurs m b by
    obtain ⟨s,x,y⟩ := h
    obtain ⟨g,t⟩ := this s x y
    exact ⟨⟨s,x,g⟩,t⟩
  clear h
  induction a with
  | nil =>
    intro s x g
    exact ⟨by rw [plays];trivial,s,x,g⟩
  | cons y a ih =>
    intro s x g
    rw [List.cons_append,plays] at g
    obtain ⟨q,e,d⟩ := g
    obtain ⟨u,r⟩ := ih q _ d
    rw [plays]
    exact ⟨⟨q,e,u⟩,r⟩

/-- Scripts may edit any whole action, insert one or skip one at unit cost.
Keeping an action costs zero. -/
inductive Edits : ℕ → Word → Word → Prop where
  | nil : Edits 0 [] []
  | keep {d : ℕ} {a b : Word} (x : Act) (h : Edits d a b) : Edits d (x::a) (x::b)
  | sub {d : ℕ} {a b : Word} (x y : Act) (h : Edits d a b) : Edits (d+1) (x::a) (y::b)
  | del {d : ℕ} {a b : Word} (x : Act) (h : Edits d a b) : Edits (d+1) (x::a) b
  | ins {d : ℕ} {a b : Word} (x : Act) (h : Edits d a b) : Edits (d+1) a (x::b)

theorem unchanged (h : Edits 0 v w) : v=w := by
  generalize e : 0=d at h
  induction h with
  | nil => rfl
  | keep x _ ih => rw [ih e]
  | sub | del | ins => omega

theorem split {d : ℕ} (h : Edits d v w) (a b : Word) (e : v=a++b) :
    ∃ i j p q, Edits i a p ∧ Edits j b q ∧ d=i+j ∧ w=p++q := by
  induction h generalizing a b with
  | nil =>
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp e.symm
    exact ⟨0,0,[],[],.nil,.nil,rfl,rfl⟩
  | keep x h ih =>
    cases a with
    | nil => rw [List.nil_append] at e;subst b;exact ⟨0,_,[],_,.nil,.keep x h,(Nat.zero_add _).symm,rfl⟩
    | cons z a =>
      rw [List.cons_append,List.cons.injEq] at e
      obtain ⟨rfl,e⟩ := e
      obtain ⟨i,j,p,q,l,r,g,f⟩ := ih a b e
      exact ⟨i,j,_,_,.keep x l,r,g,by rw [f,List.cons_append]⟩
  | sub x y h ih =>
    cases a with
    | nil => rw [List.nil_append] at e;subst b;exact ⟨0,_,[],_,.nil,.sub x y h,(Nat.zero_add _).symm,rfl⟩
    | cons z a =>
      rw [List.cons_append,List.cons.injEq] at e
      obtain ⟨rfl,e⟩ := e
      obtain ⟨i,j,p,q,l,r,g,f⟩ := ih a b e
      exact ⟨i+1,j,_,_,.sub x y l,r,by omega,by rw [f,List.cons_append]⟩
  | del x h ih =>
    cases a with
    | nil => rw [List.nil_append] at e;subst b;exact ⟨0,_,[],_,.nil,.del x h,(Nat.zero_add _).symm,rfl⟩
    | cons z a =>
      rw [List.cons_append,List.cons.injEq] at e
      obtain ⟨rfl,e⟩ := e
      obtain ⟨i,j,p,q,l,r,g,f⟩ := ih a b e
      exact ⟨i+1,j,_,_,.del x l,r,by omega,f⟩
  | ins x _ ih =>
    obtain ⟨i,j,p,q,l,r,g,f⟩ := ih a b e
    exact ⟨i+1,j,_,_,.ins x l,r,by omega,by rw [f,List.cons_append]⟩

def Cost (m : Rules σ) (v : Word) (k : ℕ) :=
  ∀ {d w}, Edits d v w → occurs m w → k ≤ d

theorem cat {i j : ℕ} (a : Cost m v i) (b : Cost m w j) : Cost m (v++w) (i+j) := by
  intro d t e o
  obtain ⟨u,r,p,q,g,f,rfl,rfl⟩ := split e v w rfl
  obtain ⟨a1,b1⟩ := occurs_split p q o
  exact Nat.add_le_add (a g a1) (b f b1)

theorem free (m : Rules σ) (w : Word) : Cost m w 0 := fun _ _ => Nat.zero_le _

theorem oneEdit {z : Sample} (force : TotalForces z) (p : Machine 16)
    (hole : ∃ q b, p q b=none) : Cost p (moves z) 1 := by
  intro d w e r
  by_contra! h
  obtain rfl : d=0 := by omega
  obtain rfl := unchanged e
  obtain ⟨s,x,g⟩ := r
  obtain ⟨q,b,no⟩ := hole
  exact force p s x ((corresponds z p s x 16 z.size).mp g) q b no

end Cut104
#print axioms Cut104.cat
#print axioms Cut104.oneEdit
