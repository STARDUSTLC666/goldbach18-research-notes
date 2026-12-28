import DualLine
/-! A successful exit with left component at least eight carries a
second unary block of length at least nine. The left component here
is the more distant block, counted from the head. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace TM17.Dual.Reset

def clear (x : Config 17) : Prop :=
  ∀ p q, 8≤p → 2≤q → x≠signal p q

def short : ℕ → Bits → Bool
  | 0, _ => false
  | _+1, [] => true
  | n+1, b::l => !b || short n l

def gap : Bits → Bool
  | [] => true
  | true::l => gap l
  | false::l => short 9 l

def safe (x : Tape 17) : Bool :=
  x.s != 9 || x.here || x.left[0]?.getD false || x.left[1]?.getD false ||
  !x.left[2]?.getD false || !x.left[3]?.getD false || !x.left[4]?.getD false ||
  gap (x.left.drop 2)

theorem short_false (n : ℕ) (l : Bits)
    (full : ∀ j, j<n → l[j]?.getD false = true) : short n l = false := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    have z := full 0 (by omega)
    cases l with
    | nil => contradiction
    | cons b l =>
      change b=true at z
      subst b
      exact ih l (fun j h => full (j+1) (by omega))

theorem gap_false (n : ℕ) (l : Bits)
    (first : ∀ j, j<n → l[j]?.getD false = true)
    (hole : l[n]?.getD false = false)
    (next : ∀ j, j<9 → l[n+1+j]?.getD false = true) :
    gap l = false := by
  induction n generalizing l with
  | zero =>
    cases l with
    | nil => have h := next 0 (by decide); contradiction
    | cons b l =>
      change b=false at hole
      subst b
      apply short_false 9 l
      intro j h
      simpa [Nat.add_comm] using next j h
  | succ n ih =>
    have z := first 0 (by omega)
    cases l with
    | nil => contradiction
    | cons b l =>
      change b=true at z
      subst b
      apply ih l (fun j h => first (j+1) (by omega)) hole
      intro j h
      have e := next j h
      rw [show n+1+1+j=n+1+j+1 by omega] at e
      exact e

theorem sound {x : Tape 17} (h : safe x=true) : clear (view x) := by
  intro p q hp hq e
  have bits (j : ℕ) : x.left[j]?.getD false = (signal p q).2 (Int.negSucc j) :=
    congrArg (fun c : Config 17 => c.2 (Int.negSucc j)) e
  have f (j : ℕ) (lo : 2≤j) (hi : j<q+3) : x.left[j]?.getD false = true := by
    rw [bits]
    apply decide_eq_true
    omega
  have v : gap (x.left.drop 2)=false := by
    apply gap_false (q+1)
    · intro j hj
      rw [List.getElem?_drop]
      exact f _ (by omega) (by omega)
    · rw [List.getElem?_drop,bits]
      apply decide_eq_false
      omega
    · intro j hj
      rw [List.getElem?_drop,bits]
      apply decide_eq_true
      omega
  have s : x.s=9 := congrArg Prod.fst e
  have b : x.here=false := (congrArg (fun c : Config 17 => c.2 0) e).trans (signalRead p q)
  have z (j : ℕ) (hj : j<2) : x.left[j]?.getD false = false := by
    rw [bits]
    apply decide_eq_false
    omega
  unfold safe at h
  rw [s,b,z 0 (by decide),z 1 (by decide),f 2 (by decide) (by omega),
    f 3 (by decide) (by omega),f 4 (by decide) (by omega),v] at h
  contradiction

end TM17.Dual.Reset
#print axioms TM17.Dual.Reset.sound
