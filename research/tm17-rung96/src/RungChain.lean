import RungRise
/-! A chain uses strictly decreasing left primes on consecutive even rows.
The largest available first left prime gives a maximum-length chain. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace TM17.Rung

def Good (n p a : ℕ) := a≤p ∧ a≤n ∧ a.Prime ∧ (n-a).Prime
def Best (n p a : ℕ) := Good n p a ∧ ∀ b, Good n p b → b≤a

inductive Chain : ℕ → ℕ → ℕ → Prop
  | nil (n p : ℕ) : Chain n p 0
  | cons {n p a k : ℕ} (g : Good n p a) (tail : Chain (n+2) (a-1) k) :
      Chain n p (k+1)

def Longest (n p k : ℕ) := Chain n p k ∧ ∀ j, Chain n p j → j≤k

variable {n p a b i j k : ℕ}

theorem Chain.lift (h : Chain n p k) (le : p≤b) : Chain n b k := by
  cases h with
  | nil => exact .nil n b
  | cons g tail => exact .cons ⟨g.1.trans le,g.2⟩ tail

theorem Chain.bound (h : Chain n p k) : k≤p := by
  induction h with
  | nil => omega
  | cons g _ ih => have := g.1;have := g.2.2.1.two_le;omega

theorem Longest.zero (none : ∀ a, ¬Good n p a) : Longest n p 0 := by
  refine ⟨.nil n p,?_⟩
  intro j h
  cases h with
  | nil => omega
  | cons g _ => exact (none _ g).elim

theorem Longest.add (b : Best n p a) (tail : Longest (n+2) (a-1) k) :
    Longest n p (k+1) := by
  refine ⟨.cons b.1 tail.1,?_⟩
  intro i h
  cases h with
  | nil => omega
  | cons g rest =>
    have le := b.2 _ g
    exact Nat.succ_le_succ (tail.2 _ (rest.lift (by omega)))

theorem Longest.unique (x : Longest n p i) (y : Longest n p j) : i=j :=
  Nat.le_antisymm (y.2 _ x.1) (x.2 _ y.1)

def candidate (n p : ℕ) := view (pair p (n-p) [false] [])
def endConfig (n : ℕ) := view (stop (n+2) [] [])

inductive Route : ℕ → ℕ → ℕ → Prop
  | miss {n p : ℕ} (none : ∀ a, ¬Good n p a)
      (run : reaches table (candidate n p) (endConfig n)) : Route n p 0
  | hit {n p a k : ℕ} (g : Best n p a)
      (run : reaches table (candidate n p) (candidate (n+2) (a-1)))
      (tail : Route (n+2) (a-1) k) : Route n p (k+1)

theorem Route.maximal (h : Route n p k) : Longest n p k := by
  induction h with
  | miss none _ => exact Longest.zero none
  | hit g _ _ ih => exact ih.add g

theorem Route.finish (h : Route n p k) :
    reaches table (candidate n p) (endConfig (n+2*k)) := by
  induction h with
  | miss _ g => exact g
  | @hit n p a k b g r ih =>
    rw [show n+2*(k+1)=n+2+2*k by omega]
    exact g.trans ih

theorem Route.allRows (h : Route n p k) (lt : i<k) : Has (n+2*i) := by
  induction h generalizing i with
  | miss => omega
  | @hit n p a k b g r ih =>
    cases i with
    | zero =>
      obtain ⟨_,le,x,y⟩ := b.1
      exact ⟨a,n-a,x,y,by omega⟩
    | succ i =>
      rw [show n+2*(i+1)=n+2+2*i by omega]
      exact ih (by omega)

end TM17.Rung
#print axioms TM17.Rung.Route.maximal
#print axioms TM17.Rung.Route.finish
#print axioms TM17.Rung.Route.allRows
