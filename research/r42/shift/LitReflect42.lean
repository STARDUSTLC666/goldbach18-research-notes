import LitProgram42
/-! Reflection with rejection of the C(2,2) pattern before the endpoint.
The guard uses tape data alone, so coincident state labels are harmless. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Goldbach18.Mirror41.Shift.Lit
variable {k : ℕ} {M : Machine k} {s : Shift M} {x y z : Config k} {n m : ℕ}

def Segment (s : Shift M) (n : ℕ) (x y : Config k) :=
  run M x n=some y ∧ ∀ i<n, run M x i≠some (pair s.qO 2 2)

theorem Segment.join (h : Segment s n x y) (g : Segment s m y z) : Segment s (n+m) x z := by
  constructor
  · rw [run_add,h.1];exact g.1
  intro i p
  by_cases l : i<n
  · exact h.2 _ l
  rw [show i=n+(i-n) by omega,run_add,h.1]
  exact g.2 _ (by omega)

theorem Segment.push (a : step M x=some y) (b : x≠pair s.qO 2 2) (h : Segment s n y z) :
    Segment s (n+1) x z := by
  have first : Segment s 1 x y := by
    refine ⟨a,?_⟩
    intro i p e
    rw [show i=0 by omega] at e
    exact b (Option.some.inj e)
  rw [Nat.add_comm]
  exact first.join h

def away (b : ℤ → Bool) :=
  !(b 0) || b (-1) || b 3 || !(b 4) || !(b 5) || !(b 6) || b 7 || b 8

def journey (P : Machine 19) : ℕ → Tape 19 → Option (Tape 19)
  | 0, x => some x
  | t+1, x => if away (view x).2 then (finiteStep P x).bind (journey P t) else none

theorem sound {P : Machine 19} {a b : Tape 19}
    (o : obeys s P) (e : journey P n a=some b) :
    Segment s n (decoded s a) (decoded s b) := by
  induction n generalizing a with
  | zero =>
    rw [journey] at e
    obtain rfl := Option.some.inj e
    exact ⟨rfl,fun _ l => (Nat.not_lt_zero _ l).elim⟩
  | succ n ih =>
    rw [journey] at e
    split at e
    · rename_i h
      have v : decoded s a ≠ pair s.qO 2 2 := by
        intro u
        change away (decoded s a).2 = true at h
        rw [u] at h
        contradiction
      cases x : finiteStep P a with
      | none => rw [x] at e;contradiction
      | some y =>
        rw [x] at e
        exact Segment.push (correct_step o x) v (ih e)
    contradiction

def initial : Tape 19 := ⟨5,[],false,[true]⟩
def middle : Tape 19 := ⟨12,false::one 10 [false],false,[]⟩
def after : Tape 19 := ⟨17,one 9 [false],true,[true,true,false]⟩
def finish : Tape 19 := pairTape 12 8 2 [false] []

theorem starts (s : Shift M) : decoded s initial=seed s.qL 1 := (seed_right _).symm
theorem ends (s : Shift M) : decoded s finish=pair s.qO 8 2 :=
  view_pairTape (allZero_cons allZero_nil) allZero_nil
end Goldbach18.Mirror41.Shift.Lit
#print axioms Goldbach18.Mirror41.Shift.Lit.sound
