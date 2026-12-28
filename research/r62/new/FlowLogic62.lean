import FlowHalf62
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
namespace New18.Room.Flow62
open Head Rotor34 Flow41 Orbit31 Control Contact36 Flow58 Flow59 Flow60
variable {i j k t u a b n m s p q : ℕ} {c d : ℤ}


/-- A Mealy machine reads a bit and emits its answer immediately. -/
structure Monitor (α : Type) where
  start : α
  advance : α → Bool → α
  output : α → Bool → Bool

variable {α : Type} (mtr : Monitor α)

def reg (f : ℕ → Bool) : ℕ → α
  | 0 => mtr.start
  | n+1 => mtr.advance (reg f n) (f n)

def detect (f : ℕ → Bool) (n : ℕ) := mtr.output (reg mtr f n) (f n)
def Accurate := ∀ f n, detect mtr f n=true ↔ ∃ j, n=j+31 ∧ Subword f j

theorem allClear (h : Accurate mtr) :
    FullNoRepeat ↔ ∀ c n, detect mtr (along c 0) n=false := by
  rw [forbidden]
  constructor
  · intro x c n
    apply (Bool.not_eq_true _).mp
    intro g
    obtain ⟨j,_,u⟩ := (h _ _).mp g
    obtain ⟨t,_,w⟩ := (future c 0).mp ⟨j,u⟩
    exact x c _ w
  intro u c t g
  obtain ⟨n,v⟩ := (future c 0).mpr ⟨t,Nat.zero_le _,g⟩
  have e := (h _ _).mpr ⟨n,rfl,v⟩
  rw [u] at e
  contradiction

def sequence (j : ℕ) := decide (j=1 ∨ j=2 ∨ j=31)

lemma reference : Subword sequence 0 := by
  refine ⟨rfl,?_,rfl⟩
  intro i l r
  rw [sequence,decide_eq_decide]
  omega

/-- Deleting any nonempty portion of the first 31 inputs cannot
preserve the state. Otherwise the final bit would alarm too soon. -/
theorem separate (h : Accurate mtr) (lt : i < j) (last : j≤31)
    (same : reg mtr sequence i=reg mtr sequence j) : False := by
  let g : ℕ → Bool := fun k => if k < i then sequence k else sequence (j+(k-i))
  have start (a : ℕ) (b : a ≤ i) : reg mtr g a=reg mtr sequence a := by
    induction a with
    | zero => rfl
    | succ a ih =>
      rw [reg,reg,ih (by omega)]
      have x : g a=sequence a := ite_eq_left (by omega)
      rw [x]
  have bits (a : ℕ) : g (i+a)=sequence (j+a) := by simp [g]
  have later (a : ℕ) : reg mtr g (i+a)=reg mtr sequence (j+a) := by
    induction a with
    | zero => exact (start _ le_rfl).trans same
    | succ a ih => rw [←Nat.add_assoc,←Nat.add_assoc,reg,reg,ih,bits]
  have fires : detect mtr g (i+(31-j))=true := by
    rw [detect,later,bits,Nat.add_sub_of_le last]
    exact (h _ _).mpr ⟨0,rfl,reference⟩
  obtain ⟨_,e,_⟩ := (h _ _).mp fires
  omega

theorem minimal [Fintype α] (h : Accurate mtr) : 32 ≤ Fintype.card α := by
  let f (i : Fin 32) := reg mtr sequence i.val
  have q : Function.Injective f := by
    intro i j e
    rcases lt_trichotomy i.val j.val with l|l|l
    · exact (separate mtr h l (by omega) e).elim
    · exact Fin.ext l
    exact (separate mtr h l (by omega) e.symm).elim
  simpa using Fintype.card_le_of_injective _ q

end New18.Room.Flow62
#print axioms New18.Room.Flow62.allClear
#print axioms New18.Room.Flow62.separate
#print axioms New18.Room.Flow62.minimal
