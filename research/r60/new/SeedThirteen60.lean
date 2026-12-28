import SeedBarrier60
/-! A thirteen-entry obstruction. State letters are variables and may coincide. -/
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace Goldbach18.Seed60
open Twin33 Seed54 Cross49 Rise56 Seed59 Unit50
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q a b n t u : ℕ}
  {x y : Config k} {i j : ℤ}


lemma Under.run_eq (g : Under M x i n y j) : run M x n=some y := by
  induction g with
  | done => rfl
  | before _ e _ ih =>
    rw [Nat.add_comm,run_add]
    change (step M _).bind _ = _
    unfold step
    unfold Twin33.read act at e
    dsimp only
    rw [e]
    exact ih

private lemma edge {s t : Fin k} {b v d : Bool} (e : act M s b=some (v,d,t))
    (st : x.1=s) (rd : x.2 0=b) (pos : 0 < i) (align : i-dir d=j)
    (eq : y=move x v (dir d) t) : Under M x i 1 y j := by
  subst y j
  exact .before pos (by unfold Twin33.read;rw [st,rd];exact e) (.done _ _)

theorem thirteen {A B D E F O P Q R : Fin k} (v : Valid M O z)
    (eO1 : act M O true=some (true,true,R))
    (eR1 : act M R true=some (true,true,B))
    (eB1 : act M B true=some (false,false,D))
    (eD1 : act M D true=some (false,true,Q))
    (eQ0 : act M Q false=some (true,false,E))
    (eE0 : act M E false=some (true,false,B))
    (eD0 : act M D false=some (false,false,F))
    (eF0 : act M F false=some (true,false,Q))
    (eB0 : act M B false=some (false,false,A))
    (eA0 : act M A false=some (true,true,P))
    (eP0 : act M P false=some (false,true,O))
    (eF1 : act M F true=some (false,true,O))
    (eO0 : act M O false=some (false,true,D)) : False := by
  let x0 : Config k := (O,fun i => decide (0 ≤ i))
  let x1 : Config k := (R,fun i => decide (i = -1 ∨ 0 ≤ i))
  let x2 : Config k := (B,fun i => decide (i = -2 ∨ i = -1 ∨ 0 ≤ i))
  let x3 : Config k := (D,fun i => decide (i = -1 ∨ i=0 ∨ 2 ≤ i))
  let x4 : Config k := (Q,fun i => decide (i = -2 ∨ 1 ≤ i))
  let x5 : Config k := (E,fun i => decide (i = -1 ∨ 1 ≤ i))
  let x6 : Config k := (B,fun i => decide (0 ≤ i))
  let x7 : Config k := (D,fun i => decide (2 ≤ i))
  let x8 : Config k := (F,fun i => decide (3 ≤ i))
  let x9 : Config k := (Q,fun i => decide (i=1 ∨ 4 ≤ i))
  let x10 : Config k := (E,fun i => decide (i=1 ∨ i=2 ∨ 5 ≤ i))
  let x11 : Config k := (B,fun i => decide (i=1 ∨ i=2 ∨ i=3 ∨ 6 ≤ i))
  let x12 : Config k := (A,fun i => decide (i=2 ∨ i=3 ∨ i=4 ∨ 7 ≤ i))
  let x13 : Config k := (P,fun i => decide (i = -1 ∨ i=1 ∨ i=2 ∨ i=3 ∨ 6 ≤ i))
  let x14 : Config k := (O,fun i => decide (i = -2 ∨ i=0 ∨ i=1 ∨ i=2 ∨ 5 ≤ i))
  let x15 : Config k := (R,fun i => decide (i = -3 ∨ i = -1 ∨ i=0 ∨ i=1 ∨ 4 ≤ i))
  let x16 : Config k := (B,fun i => decide (i = -4 ∨ i = -2 ∨ i = -1 ∨ i=0 ∨ 3 ≤ i))
  let x17 : Config k := (D,fun i => decide (i = -3 ∨ i = -1 ∨ i=0 ∨ 4 ≤ i))
  let x18 : Config k := (Q,fun i => decide (i = -4 ∨ i = -2 ∨ 3 ≤ i))
  let x19 : Config k := (E,fun i => decide (i = -3 ∨ i = -1 ∨ i=1 ∨ 4 ≤ i))
  let x20 : Config k := (B,fun i => decide (i = -2 ∨ i=0 ∨ i=1 ∨ i=2 ∨ 5 ≤ i))
  let x21 : Config k := (D,fun i => decide (i = -1 ∨ i=2 ∨ i=3 ∨ 6 ≤ i))
  let x22 : Config k := (F,fun i => decide (i=0 ∨ i=3 ∨ i=4 ∨ 7 ≤ i))
  let x23 : Config k := (O,fun i => decide (i=2 ∨ i=3 ∨ 6 ≤ i))
  let x24 : Config k := (D,fun i => decide (i=1 ∨ i=2 ∨ 5 ≤ i))
  let x25 : Config k := (F,fun i => decide (i=2 ∨ i=3 ∨ 6 ≤ i))
  let x26 : Config k := (Q,fun i => decide (i=1 ∨ i=3 ∨ i=4 ∨ 7 ≤ i))
  have a0 : Under M x0 3 1 x1 2 := by
    refine edge eO1 rfl (by simp [x0]) (by decide) rfl (Prod.ext rfl ?_)
    funext i
    simp only [move,show dir true = 1 by rfl,x0,x1]
    split
    · apply decide_eq_true
      omega
    rw [decide_eq_decide]
    omega
  have a1 : Under M x1 2 1 x2 1 := by
    refine edge eR1 rfl (by simp [x1]) (by decide) rfl (Prod.ext rfl ?_)
    funext i
    simp only [move,show dir true = 1 by rfl,x1,x2]
    split
    · apply decide_eq_true
      omega
    rw [decide_eq_decide]
    omega
  have a2 : Under M x2 1 1 x3 2 := by
    refine edge eB1 rfl (by simp [x2]) (by decide) rfl (Prod.ext rfl ?_)
    funext i
    simp only [move,show dir false = -1 by rfl,x2,x3]
    split
    · apply decide_eq_false
      omega
    rw [decide_eq_decide]
    omega
  have a3 : Under M x3 2 1 x4 1 := by
    refine edge eD1 rfl (by simp [x3]) (by decide) rfl (Prod.ext rfl ?_)
    funext i
    simp only [move,show dir true = 1 by rfl,x3,x4]
    split
    · apply decide_eq_false
      omega
    rw [decide_eq_decide]
    omega
  have a4 : Under M x4 1 1 x5 2 := by
    refine edge eQ0 rfl (by simp [x4]) (by decide) rfl (Prod.ext rfl ?_)
    funext i
    simp only [move,show dir false = -1 by rfl,x4,x5]
    split
    · apply decide_eq_true
      omega
    rw [decide_eq_decide]
    omega
  have a5 : Under M x5 2 1 x6 3 := by
    refine edge eE0 rfl (by simp [x5]) (by decide) rfl (Prod.ext rfl ?_)
    funext i
    simp only [move,show dir false = -1 by rfl,x5,x6]
    split
    · apply decide_eq_true
      omega
    rw [decide_eq_decide]
    omega
  have a6 : Under M x6 3 1 x7 4 := by
    refine edge eB1 rfl (by simp [x6]) (by decide) rfl (Prod.ext rfl ?_)
    funext i
    simp only [move,show dir false = -1 by rfl,x6,x7]
    split
    · apply decide_eq_false
      omega
    rw [decide_eq_decide]
    omega
  have a7 : Under M x7 4 1 x8 5 := by
    refine edge eD0 rfl (by simp [x7]) (by decide) rfl (Prod.ext rfl ?_)
    funext i
    simp only [move,show dir false = -1 by rfl,x7,x8]
    split
    · apply decide_eq_false
      omega
    rw [decide_eq_decide]
    omega
  have a8 : Under M x8 5 1 x9 6 := by
    refine edge eF0 rfl (by simp [x8]) (by decide) rfl (Prod.ext rfl ?_)
    funext i
    simp only [move,show dir false = -1 by rfl,x8,x9]
    split
    · apply decide_eq_true
      omega
    rw [decide_eq_decide]
    omega
  have a9 : Under M x9 2 1 x10 3 := by
    refine edge eQ0 rfl (by simp [x9]) (by decide) rfl (Prod.ext rfl ?_)
    funext i
    simp only [move,show dir false = -1 by rfl,x9,x10]
    split
    · apply decide_eq_true
      omega
    rw [decide_eq_decide]
    omega
  have a10 : Under M x10 3 1 x11 4 := by
    refine edge eE0 rfl (by simp [x10]) (by decide) rfl (Prod.ext rfl ?_)
    funext i
    simp only [move,show dir false = -1 by rfl,x10,x11]
    split
    · apply decide_eq_true
      omega
    rw [decide_eq_decide]
    omega
  have a11 : Under M x11 4 1 x12 5 := by
    refine edge eB0 rfl (by simp [x11]) (by decide) rfl (Prod.ext rfl ?_)
    funext i
    simp only [move,show dir false = -1 by rfl,x11,x12]
    split
    · apply decide_eq_false
      omega
    rw [decide_eq_decide]
    omega
  have a12 : Under M x12 5 1 x13 4 := by
    refine edge eA0 rfl (by simp [x12]) (by decide) rfl (Prod.ext rfl ?_)
    funext i
    simp only [move,show dir true = 1 by rfl,x12,x13]
    split
    · apply decide_eq_true
      omega
    rw [decide_eq_decide]
    omega
  have a13 : Under M x13 4 1 x14 3 := by
    refine edge eP0 rfl (by simp [x13]) (by decide) rfl (Prod.ext rfl ?_)
    funext i
    simp only [move,show dir true = 1 by rfl,x13,x14]
    split
    · apply decide_eq_false
      omega
    rw [decide_eq_decide]
    omega
  have a14 : Under M x14 3 1 x15 2 := by
    refine edge eO1 rfl (by simp [x14]) (by decide) rfl (Prod.ext rfl ?_)
    funext i
    simp only [move,show dir true = 1 by rfl,x14,x15]
    split
    · apply decide_eq_true
      omega
    rw [decide_eq_decide]
    omega
  have a15 : Under M x15 2 1 x16 1 := by
    refine edge eR1 rfl (by simp [x15]) (by decide) rfl (Prod.ext rfl ?_)
    funext i
    simp only [move,show dir true = 1 by rfl,x15,x16]
    split
    · apply decide_eq_true
      omega
    rw [decide_eq_decide]
    omega
  have a16 : Under M x16 1 1 x17 2 := by
    refine edge eB1 rfl (by simp [x16]) (by decide) rfl (Prod.ext rfl ?_)
    funext i
    simp only [move,show dir false = -1 by rfl,x16,x17]
    split
    · apply decide_eq_false
      omega
    rw [decide_eq_decide]
    omega
  have a17 : Under M x17 2 1 x18 1 := by
    refine edge eD1 rfl (by simp [x17]) (by decide) rfl (Prod.ext rfl ?_)
    funext i
    simp only [move,show dir true = 1 by rfl,x17,x18]
    split
    · apply decide_eq_false
      omega
    rw [decide_eq_decide]
    omega
  have a18 : Under M x18 1 1 x19 2 := by
    refine edge eQ0 rfl (by simp [x18]) (by decide) rfl (Prod.ext rfl ?_)
    funext i
    simp only [move,show dir false = -1 by rfl,x18,x19]
    split
    · apply decide_eq_true
      omega
    rw [decide_eq_decide]
    omega
  have a19 : Under M x19 2 1 x20 3 := by
    refine edge eE0 rfl (by simp [x19]) (by decide) rfl (Prod.ext rfl ?_)
    funext i
    simp only [move,show dir false = -1 by rfl,x19,x20]
    split
    · apply decide_eq_true
      omega
    rw [decide_eq_decide]
    omega
  have a20 : Under M x20 3 1 x21 4 := by
    refine edge eB1 rfl (by simp [x20]) (by decide) rfl (Prod.ext rfl ?_)
    funext i
    simp only [move,show dir false = -1 by rfl,x20,x21]
    split
    · apply decide_eq_false
      omega
    rw [decide_eq_decide]
    omega
  have a21 : Under M x21 4 1 x22 5 := by
    refine edge eD0 rfl (by simp [x21]) (by decide) rfl (Prod.ext rfl ?_)
    funext i
    simp only [move,show dir false = -1 by rfl,x21,x22]
    split
    · apply decide_eq_false
      omega
    rw [decide_eq_decide]
    omega
  have a22 : Under M x22 5 1 x23 4 := by
    refine edge eF1 rfl (by simp [x22]) (by decide) rfl (Prod.ext rfl ?_)
    funext i
    simp only [move,show dir true = 1 by rfl,x22,x23]
    split
    · apply decide_eq_false
      omega
    rw [decide_eq_decide]
    omega
  have a23 : Under M x23 4 1 x24 3 := by
    refine edge eO0 rfl (by simp [x23]) (by decide) rfl (Prod.ext rfl ?_)
    funext i
    simp only [move,show dir true = 1 by rfl,x23,x24]
    split
    · apply decide_eq_false
      omega
    rw [decide_eq_decide]
    omega
  have a24 : Under M x24 3 1 x25 4 := by
    refine edge eD0 rfl (by simp [x24]) (by decide) rfl (Prod.ext rfl ?_)
    funext i
    simp only [move,show dir false = -1 by rfl,x24,x25]
    split
    · apply decide_eq_false
      omega
    rw [decide_eq_decide]
    omega
  have a25 : Under M x25 4 1 x26 5 := by
    refine edge eF0 rfl (by simp [x25]) (by decide) rfl (Prod.ext rfl ?_)
    funext i
    simp only [move,show dir false = -1 by rfl,x25,x26]
    split
    · apply decide_eq_true
      omega
    rw [decide_eq_decide]
    omega
  have h : run M (ray O) 9=some x9 := ((((((((a0.trans a1).trans a2).trans a3).trans a4).trans a5).trans a6).trans a7).trans a8).run_eq
  have g : Under M x9 2 17 x26 5 := ((((((((((((((((a9.trans a10).trans a11).trans a12).trans a13).trans a14).trans a15).trans a16).trans a17).trans a18).trans a19).trans a20).trans a21).trans a22).trans a23).trans a24).trans a25)
  refine blocked v (.inl rfl) h g (by decide) ⟨rfl,?_⟩ (by decide)
  intro i hi
  simp only [x9,x26,decide_eq_decide]
  omega

end Goldbach18.Seed60
#print axioms Goldbach18.Seed60.thirteen
