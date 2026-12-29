import OrbitCore
/-! The first B0 return after a composite decision. Slot 7 is D1,
8 is E0, and 9 is E1. Both time and workspace are unbounded. The finite zipper represents
a doubly infinite tape by implicit zero extension on either side. -/
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 12000
namespace TM17.OrbitCheck

abbrev Cell := Tape 17
abbrev Action := Move 17
abbrev Plan := Fin 17 → Bool → Option Action

def left9 : Cell := Orbit.gate 9 2 [false] (one 4 [])
def right9 : Cell := Orbit.gate 9 2 (Orbit.back 89 []) []
def pos (x : Cell) := 2*x.s.val + (if x.here then 1 else 0)
def core : Plan := fun s b =>
  if (s=3 ∧ b=true) ∨ s=4 then none else act Orbit.table s b

def fill (p : Plan) (i : ℕ) (u : Action) : Plan :=
  fun s b => if 2*s.val+(if b then 1 else 0)=i then some u else p s b

def answers : List Action :=
  (List.finRange 17).flatMap fun s =>
    [(false,false,s),(false,true,s),(true,false,s),(true,true,s)]

def suff : ℕ → Bits → Bool
  | 0,_ => true
  | _+1,[] => false
  | i+1,b::l => b && suff i l

def Completes (m : Machine 17) (p : Plan) :=
  ∀ s b u, p s b=some u → act m s b=some u

def Legal (m : Machine 17) (n : ℕ) : ℕ → Cell → Prop
  | 0,x => pos x=2 ∧ suff n x.right=true
  | t+1,x => pos x≠2 ∧ ∃ u, act m x.s x.here=some u ∧ Legal m n t (moveTape x u)

def Handles (m : Machine 17) :=
  (∃ t, Legal m 5 t left9) ∧ ∃ t, Legal m 7 t right9

def B0 (c : Config 17) := c.1=1 ∧ c.2 0=false

def First (m : Machine 17) (n t : ℕ) (c : Config 17) :=
  (∃ y, run m c t=some y ∧ B0 y ∧ ∀ j : ℕ, j<n → y.2 (.ofNat (j+1))=true) ∧
    ∀ i, i<t → ∀ y, run m c i=some y → ¬B0 y

variable {m : Machine 17} {x : Cell} {n t : ℕ}

theorem seen : B0 (view x) ↔ pos x=2 := by
  change (x.s=1 ∧ x.here=false) ↔ _
  unfold pos
  cases e : x.here
  · simp only [Bool.false_eq_true,↓reduceIte, and_true]
    constructor
    · intro h; rw [h];rfl
    · intro h; apply Fin.ext; omega
  · simp

theorem enough {r : Bits} (g : ∀ j : ℕ, j<n → r[j]?.getD false=true) :
    suff n r=true := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    have a := g 0 (by omega)
    cases r with
    | nil => contradiction
    | cons b r =>
      change b=true at a
      rw [suff,a,Bool.true_and]
      exact ih (fun j h => g (j+1) (by omega))

theorem oneMore (m : Machine 17) (x : Cell) (j : ℕ) :
    run m (view x) (j+1) = (act m x.s x.here).bind
      (fun u => run m (view (moveTape x u)) j) := by
  rw [Nat.add_comm,run_add]
  have mv : run m (view x) 1 =
      (act m x.s x.here).map (fun u => view (moveTape x u)) := by
    change step m (view x) = _
    unfold step
    change Option.map _ (act m x.s x.here)=_
    cases act m x.s x.here with
    | none => rfl
    | some u => exact congrArg some (moveTape_view x u).symm
  rw [mv]
  cases act m x.s x.here <;> rfl

theorem firstLegal (h : First m n t (view x)) : Legal m n t x := by
  induction t generalizing x with
  | zero =>
    obtain ⟨⟨y,eq,atb,s⟩,_⟩ := h
    change some (view x)=some y at eq
    cases eq
    rw [Legal]
    exact ⟨seen.mp atb, enough s⟩
  | succ t ih =>
    obtain ⟨⟨y,eq,atb,s⟩,early⟩ := h
    rw [Legal]
    refine ⟨fun g => early 0 (by omega) _ rfl (seen.mpr g), ?_⟩
    rw [oneMore] at eq
    cases a : act m x.s x.here with
    | none => rw [a] at eq;contradiction
    | some u =>
      rw [a, Option.bind_some] at eq
      refine ⟨u,rfl,ih ⟨⟨y,eq,atb,s⟩,?_⟩⟩
      intro i lt z r
      apply early (i+1) (by omega) z
      rw [oneMore,a,Option.bind_some,r]

def Hit (m : Machine 17) (t : ℕ) (c : Config 17) :=
  ∃ y, run m c t=some y ∧ B0 y

theorem legalHit (h : Legal m n t x) : Hit m t (view x) := by
  induction t generalizing x with
  | zero =>
    rw [Legal] at h
    exact ⟨_, rfl, seen.mpr h.1⟩
  | succ t ih =>
    rw [Legal] at h
    obtain ⟨_,u,a,g⟩ := h
    obtain ⟨y,r,b⟩ := ih g
    exact ⟨y, by rw [oneMore,a,Option.bind_some,r], b⟩

end TM17.OrbitCheck
