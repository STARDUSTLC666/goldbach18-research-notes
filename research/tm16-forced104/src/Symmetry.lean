import Four
/-! Reflection and symbol exchange can be chosen independently
for each of the four trace fragments. -/
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 40000
namespace Cut104
open ZeroStart
variable {n : ℕ} {σ : Type}

def change (c b : Bool) := if c then !b else b
theorem twice (c b : Bool) : change c (change c b)=b := by cases c <;> cases b <;> rfl
def side (d : Bool) (i : ℤ) := if d then -i else i
def tape (g : Bool × Bool) (x : ℤ → Bool) := fun i => change g.1 (x (side g.2 i))
def move (g : Bool × Bool) (a : Act) : Act := (change g.1 a.1,change g.2 a.2)
def transform (g : Bool × Bool) (m : Rules σ) : Rules σ := fun s b =>
  (m s (change g.1 b)).map fun (w,d,q) => (change g.1 w,change g.2 d,q)
def recode (g : Bool × Bool) (z : Sample) := (moves z).map (move g)

theorem shiftTape (g : Bool × Bool) (x : ℤ → Bool) (w d : Bool) :
    tape g (shift x (change g.1 w) (change g.2 d)) = shift (tape g x) w d := by
  funext i
  have e : side g.2 i + (if change g.2 d then 1 else -1) =
      side g.2 (i + (if d then 1 else -1)) := by
    cases h : g.2 <;> cases d <;> simp [side,change] <;> omega
  have z : ∀ j, side g.2 j = 0 ↔ j=0 := by
    intro j
    cases g.2 <;> simp [side]
  simp only [tape,shift]
  simp only [e,z]
  split_ifs <;> first | exact twice _ _ | rfl

theorem transfer (g : Bool × Bool) (m : Rules σ) (s : σ) (x : ℤ → Bool)
    (w : Word) (a : plays m s x (w.map (move g))) :
    plays (transform g m) s (tape g x) w := by
  induction w generalizing s x with
  | nil => exact True.intro
  | cons b w ih =>
    rw [List.map_cons,plays] at a
    obtain ⟨q,h,y⟩ := a
    have e : change g.1 (tape g x 0)=x 0 := by
      unfold tape
      rw [twice]
      simp [side]
    rw [plays]
    refine ⟨q,?_,?_⟩
    · unfold transform
      rw [e,h]
      simp only [move,Option.map_some,twice]
    · rw [←shiftTape]
      exact ih _ _ y

theorem stillHole (m : Machine n) (h : hole m) (g : Bool × Bool) :
    hole (transform g m) := by
  obtain ⟨s,b,v⟩ := h
  exact ⟨s,change g.1 b,by rw [transform,twice,v];rfl⟩

theorem costSymm {z : Sample} (h : TotalForces z) (g : Bool × Bool)
    (m : Machine 16) (part : hole m) : Cost m (recode g z) 1 := by
  intro d w e hrun
  by_contra! low
  obtain rfl : d=0 := by omega
  obtain rfl := unchanged e
  obtain ⟨s,x,r⟩ := hrun
  exact total h (transform g m) ⟨s,_,transfer g m s x (moves z) r⟩ (stillHole m part g)

theorem robust (le : n ≤ 16) (m : Machine n) (part : hole m)
    (a b c : Word) (g₀ g₁ g₂ g₃ : Bool × Bool) :
    Cost m (recode g₀ t00 ++ (a ++ (recode g₁ t10 ++ (b ++
      (recode g₂ t20 ++ (c ++ recode g₃ t30)))))) 4 := by
  obtain ⟨⟨_,A⟩,⟨_,B⟩,⟨_,C⟩,⟨_,D⟩⟩ := four
  have h := liftHole le m part
  intro d w e o
  exact priceLift le m (cat (costSymm A g₀ _ h) (cat (free _ a)
    (cat (costSymm B g₁ _ h) (cat (free _ b)
    (cat (costSymm C g₂ _ h) (cat (free _ c) (costSymm D g₃ _ h))))))) e o

end Cut104
#print axioms Cut104.robust
