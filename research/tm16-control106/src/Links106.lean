import Schedule106
/-! Every return to a cell links an unknown output bit to an unknown
input column. Only positions before the first return need inspection. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace R106
variable {u : Log} {m v : ℕ}

theorem branch (j : ℕ) (h : Agrees u m v) (fresh : bit v j=false)
    (a : Agrees u (m ||| 2^j) v → Modes u)
    (b : Agrees u (m ||| 2^j) (v ||| 2^j) → Modes u) : Modes u := by
  unfold bit at fresh
  cases e : u.dir j
  · apply a
    intro k l p
    simp only [bit,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at p
    rcases p with g|rfl
    · exact h k l g
    exact e.trans fresh.symm
  · apply b
    intro k l p
    unfold bit
    simp only [bit,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at p
    rw [Nat.testBit_or,Nat.testBit_two_pow]
    by_cases eq : j=k
    · subst k;simp [e]
    simpa [eq,bit] using h k l (p.resolve_right eq)

def skip (m v i : ℕ) (h : ℤ) : ℕ → Bool
  | 0 => h == 0
  | k+1 => (h != 0) && bit m (edge i) &&
    skip m v (i+1) (h+sign (bit v (edge i))) k

theorem skipSound (h : Agrees u m v) (x : ℤ) (i k : ℕ) (d : ℤ)
    (c : skip m v i d k=true) (l : i+k≤1433) (start : u.pos i=x+d) :
    u.pos (i+k)=x ∧ u.tape (i+k) x=u.tape i x := by
  induction k generalizing i d with
  | zero =>
    simp only [skip,beq_iff_eq] at c
    simp [start,c]
  | succ k ih =>
    simp only [skip,Bool.and_eq_true,bne_iff_ne] at c
    obtain ⟨⟨a,b⟩,r⟩ := c
    have g := ih (i+1) _ r (by omega) (by rw [u.step i (by omega),start,h _ (small i) b];omega)
    rw [show i+(k+1)=i+1+k by omega]
    refine ⟨g.1,g.2.trans ?_⟩
    rw [u.update i (by omega),ite_eq_right (by omega : x≠u.pos i)]

def link (m v i n a b : ℕ) (p : Bool) :=
  decide (i+1+n≤1433) && bit m (edge i) &&
  skip m v (i+1) (sign (bit v (edge i))) n &&
  decide ((a=16+edge i ∧ b=state (i+1+n)) ∨ (b=16+edge i ∧ a=state (i+1+n))) &&
  (p == (edge (i+1+n)%2==1))

def value (u : Log) (x : ℕ) := if x<16 then u.color x else u.put (x-16)
def Eqn (u : Log) (a b : ℕ) (p : Bool) := value u a = (value u b ^^ p)

theorem arc (h : Agrees u m v) (i n a b : ℕ) (p : Bool) (c : link m v i n a b p=true) :
    Eqn u a b p := by
  simp only [link,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at c
  obtain ⟨⟨⟨⟨bound,read⟩,s⟩,eq⟩,rfl⟩ := c
  have g := skipSound h (u.pos i) (i+1) n _ s bound (by rw [u.step i (by omega),h _ (small i) read])
  have e := u.seen (i+1+n) bound
  rw [g.1,g.2,u.update i (by omega),ite_eq_left rfl] at e
  have r : value u (16+edge i)=(value u (state (i+1+n)) ^^ (edge (i+1+n)%2==1)) := by
    simp only [value,ite_eq_right (by omega : ¬16+edge i<16),ite_eq_left (stateLt _),
      Nat.add_sub_cancel_left]
    exact e
  rcases eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact r
  · unfold Eqn
    rw [r,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]

theorem append {a b c : ℕ} {p q : Bool} (l : Eqn u a b p) (r : Eqn u b c q) :
    Eqn u a c (q ^^ p) := by
  unfold Eqn at *
  rw [l,r,Bool.xor_assoc]

theorem impossible {a : ℕ} (g : Eqn u a a true) : Modes u := by
  unfold Eqn at g
  cases e : value u a <;> rw [e] at g <;> contradiction
end R106
