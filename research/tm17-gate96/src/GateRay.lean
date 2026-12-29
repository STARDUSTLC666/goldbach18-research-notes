import Tape68

/-!
The controller-cut argument uses the head-relative semantics of Tape68.
Only B1, C0 and C1 are fixed in this file.  The hub consists of E and J
and the two sweep states are P and Q.  No bound is put on return times.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace TM17.Gate

abbrev State := Fin 17
abbrev Word := ℤ → Bool
abbrev M := Machine 17

def hub (s : State) : Prop := s = 4 ∨ s = 9
def port (s : State) : Prop := s = 15 ∨ s = 16
def six (s : State) (b : Bool) : Prop := hub s ∨ port s ∧ b = false

structure Skeleton (m : M) : Prop where
  enter : ∀ (s : State) (b w d : Bool) (t : State),
    act m s b = some (w,d,t) → hub t → six s b
  toC : ∀ (s : State), act m s true = some (true,true,2) → hub s
  B1 : act m 1 true = some (false,true,1)
  C0 : act m 2 false = some (true,false,1)
  C1 : act m 2 true = some (false,true,2)

def gap : Word := fun i => decide (i ≠ 0)

def move (u : Word) (w d : Bool) : Word := fun i =>
  let j := i + if d then 1 else -1
  if j = 0 then w else u j

def visits (m : M) (x : Config 17) : Prop :=
  ∃ n y, run m x n = some y ∧ y.1 = 15

def returns (m : M) (s : State) : Prop :=
  ∃ n y, run m (s,gap) (n+1) = some y ∧ y.1 = 15

variable {m : M} {s t z : State} {u : Word} {w d : Bool}

theorem one (h : act m s (u 0) = some (w,d,t)) :
    step m (s,u) = some (t,move u w d) := by
  change (act m s (u 0)).map _ = _
  rw [h]
  rfl

theorem headStep (x : Config 17) (n : ℕ) :
    run m x (n+1) = (step m x).bind (fun y => run m y n) := by
  rw [Nat.add_comm, run_add]
  rfl

theorem after {x y : Config 17} (v : visits m x) (neq : x.1 ≠ 15)
    (st : step m x = some y) : visits m y := by
  obtain ⟨n,c,a,b⟩ := v
  cases n with
  | zero =>
    change some x = some c at a
    exact (neq ((Option.some.inj a).symm ▸ b)).elim
  | succ n =>
    rw [headStep,st,Option.bind_some] at a
    exact ⟨n,c,a,b⟩

theorem live {x : Config 17} (v : visits m x) (neq : x.1 ≠ 15) : step m x ≠ none := by
  intro h
  obtain ⟨n,c,a,b⟩ := v
  cases n with
  | zero =>
    change some x = some c at a
    exact neq ((Option.some.inj a).symm ▸ b)
  | succ n =>
    rw [headStep,h,Option.bind_none] at a
    contradiction

theorem initial (r : returns m s) (a : act m s false = some (w,d,t)) :
    visits m (t, move gap w d) := by
  obtain ⟨n,c,h,e⟩ := r
  have st : step m (s,gap) = some (t,move gap w d) := one a
  rw [headStep,st,Option.bind_some] at h
  exact ⟨n,c,h,e⟩

theorem defined (r : returns m s) : act m s false ≠ none := by
  intro e
  obtain ⟨n,c,h,_⟩ := r
  have st : step m (s,gap) = none := by
    change (act m s false).map _ = _
    rw [e]; rfl
  rw [headStep,st,Option.bind_none] at h
  contradiction

def ray (u : Word) : Prop := ∀ i : ℤ, 0 ≤ i → u i = true

theorem nextRay (a : ray u) (w : Bool) : ray (move u w true) := by
  intro i hi
  simp [move, show i + 1 ≠ 0 by omega]
  exact a (i+1) (by omega)

theorem escape (ne : s ≠ 15) (rep : act m s true = some (w,true,s)) (h : ray u) :
    ¬visits m (s,u) := by
  rintro ⟨n,y,a,b⟩
  induction n generalizing u with
  | zero =>
    change some (s,u) = some y at a
    have eq := Option.some.inj a
    rw [←eq] at b
    exact ne b
  | succ n ih =>
    have st : step m (s,u) = some (s,move u w true) := one (by rw [h 0 (by decide)];exact rep)
    rw [headStep,st,Option.bind_some] at a
    exact ih (nextRay h w) a

theorem notP (a : hub s) : s ≠ 15 := by
  rcases a with rfl|rfl <;> decide

theorem inHub (a : hub z) (b : hub t) (ne : z ≠ t) (c : hub s) : s=z ∨ s=t := by
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> rcases c with rfl|rfl <;>
    first | exact (ne rfl).elim | decide

section Routes

variable (base : Skeleton m) (ht : hub t) (t1 : act m t true = some (true,true,2))
include base ht t1

theorem viaT (a : ray u) : ¬visits m (t,u) := by
  intro v
  have st : step m (t,u) = some (2,move u true true) := one (by rw [a 0 (by decide)];exact t1)
  exact escape (by decide) base.C1 (nextRay a true) (after v (notP ht) st)

theorem leftT (w : Bool) : ¬visits m (t,move gap w false) := by
  intro v
  have st : step m (t,move gap w false) =
      some (2,move (move gap w false) true true) := one t1
  have h := after v (notP ht) st
  cases w with
  | true =>
    refine escape (by decide) base.C1 ?_ h
    intro i hi
    simp [move,gap]
  | false =>
    let u := move (move gap false false) true true
    have a : step m (2,u) = some (1,move u true false) := one base.C0
    refine escape (by decide) base.B1 ?_ (after h (by decide) a)
    intro i hi
    simp [u,move,gap]
    omega

variable (hz : hub z) (z1 : act m z true = some (true,true,t))
include hz z1

theorem viaZ (a : ray u) : ¬visits m (z,u) := by
  intro v
  have st : step m (z,u) = some (t,move u true true) := one (by rw [a 0 (by decide)];exact z1)
  exact viaT base ht t1 (nextRay a true) (after v (notP hz) st)

theorem leftZ (t0 : act m t false = none ∨ act m t false = some (false,true,z))
    (w : Bool) : ¬visits m (z,move gap w false) := by
  intro v
  have st : step m (z,move gap w false) =
      some (t,move (move gap w false) true true) := one z1
  have h := after v (notP hz) st
  cases w with
  | true =>
    refine viaT base ht t1 ?_ h
    intro i hi
    simp [move,gap]
  | false =>
    let u := move (move gap false false) true true
    rcases t0 with bad|ok
    · apply live h (notP ht)
      change (act m t false).map _ = _
      rw [bad];rfl
    · have a : step m (t,u) = some (z,move u false true) := one ok
      refine viaZ base ht t1 hz z1 ?_ (after h (notP ht) a)
      intro i hi
      simp [u,move,gap]
      omega

end Routes

theorem afterRight (w : Bool) : ray (move gap w true) := by
  intro i hi
  have ne : i + 1 ≠ 0 := by omega
  simp [move,gap,ne]

end TM17.Gate
