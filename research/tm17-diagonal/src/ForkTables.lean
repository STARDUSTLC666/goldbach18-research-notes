import ForkRow
/-! Both concrete tables use the same proof. The larger one separates
B0 from F1, introducing a true halt at Q1. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace TM17.Fork

/- 1RA1RK_0LM0RB_1LM1RM_0RC1RE_1RJ1RE_0RF1LM_0LG1LH_0LH0LI_0RA1RL_0LJ0LO_1RN1RD_0RL1RF_1LG1RB_0RN0RB_0LP1LO_0RD1RE -/
def table16 : Machine 16
  | 0 => (some (true,true,0),some (true,true,10))
  | 1 => (some (false,false,12),some (false,true,1))
  | 2 => (some (true,false,12),some (true,true,12))
  | 3 => (some (false,true,2),some (true,true,4))
  | 4 => (some (true,true,9),some (true,true,4))
  | 5 => (some (false,true,5),some (true,false,12))
  | 6 => (some (false,false,6),some (true,false,7))
  | 7 => (some (false,false,7),some (false,false,8))
  | 8 => (some (false,true,0),some (true,true,11))
  | 9 => (some (false,false,9),some (false,false,14))
  | 10 => (some (true,true,13),some (true,true,3))
  | 11 => (some (false,true,11),some (true,true,5))
  | 12 => (some (true,false,6),some (true,true,1))
  | 13 => (some (false,true,13),some (false,true,1))
  | 14 => (some (false,false,15),some (true,false,14))
  | _ => (some (false,true,3),some (true,true,4))

def j16 : Labels 16 :=
  ⟨⟨0,1,3,5,6,7,8,10,11,12,12,13⟩,2,4,9,14,15⟩

theorem rules16 : Rules j16 table16 := by
  constructor
  · constructor <;> rfl
  all_goals rfl

/- 1RA1RK_0LQ0RB_1LM1RM_0RC1RE_1RJ1RE_0RF1LM_0LG1LH_0LH0LI_0RA1RL_0LJ0LO_1RN1RD_0RL1RF_1LG1RB_0RN0RB_0LP1LO_0RD1RE_1LG--- -/
def table17 : Machine 17
  | 0 => (some (true,true,0),some (true,true,10))
  | 1 => (some (false,false,16),some (false,true,1))
  | 2 => (some (true,false,12),some (true,true,12))
  | 3 => (some (false,true,2),some (true,true,4))
  | 4 => (some (true,true,9),some (true,true,4))
  | 5 => (some (false,true,5),some (true,false,12))
  | 6 => (some (false,false,6),some (true,false,7))
  | 7 => (some (false,false,7),some (false,false,8))
  | 8 => (some (false,true,0),some (true,true,11))
  | 9 => (some (false,false,9),some (false,false,14))
  | 10 => (some (true,true,13),some (true,true,3))
  | 11 => (some (false,true,11),some (true,true,5))
  | 12 => (some (true,false,6),some (true,true,1))
  | 13 => (some (false,true,13),some (false,true,1))
  | 14 => (some (false,false,15),some (true,false,14))
  | 15 => (some (false,true,3),some (true,true,4))
  | _ => (some (true,false,6),none)

def j17 : Labels 17 :=
  ⟨⟨0,1,3,5,6,7,8,10,11,12,16,13⟩,2,4,9,14,15⟩

theorem rules17 : Rules j17 table17 := by
  constructor
  · constructor <;> rfl
  all_goals rfl

def HaltAt {k : ℕ} (m : Machine k) (x : Config k) (t : ℕ) :=
  ∃ y, run m x t=some y ∧ step m y=none

def endTape (p : ℕ) (l r : Bits) :=
  L (k:=17) 16 (true::true::false::one (p+1) (false::false::l)) (false::false::r)

theorem end17 {p : ℕ} (hp : p.Prime) (l r : Bits) :
    Go table17 (Split.testTime p+4) (pair j17 p 1 l r) (endTape p l r) := by
  have g := leftTest rules17 hp.two_le 1 l r
  rw [(test rules17 hp.two_le [] []).1.zero.mpr hp] at g
  exact g.plus (show Go table17 4 (gate j17 p 0 (false::l) (one 2 (false::false::r)))
    (endTape p l r) from rfl)

theorem noAnswerEnd {n : ℕ} (hn : 4≤n) (bad : ¬Has n) (last : (n-1).Prime)
    (l r : Bits) :
    HaltAt table17 (view (pair j17 2 (n-2) l r))
      (time 2 (n-2) (n-3)+(Split.testTime (n-1)+4)) := by
  have g := (rowNo rules17 hn bad l r).plus (end17 last l r)
  exact ⟨_,iterate_sound g,rfl⟩

theorem loop16 {p : ℕ} (hp : p.Prime) (l r : Bits) (t : ℕ) :
    let x := R (k:=16) 1 (true::true::false::one (p+1) (false::false::l)) (false::false::r)
    Go table16 (Split.testTime p+3+2*t) (pair j16 p 1 l r) x := by
  intro x
  induction t with
  | zero =>
    have g := leftTest rules16 hp.two_le 1 l r
    rw [(test rules16 hp.two_le [] []).1.zero.mpr hp] at g
    exact g.plus (show Go table16 3 (gate j16 p 0 (false::l) (one 2 (false::false::r))) x from rfl)
  | succ t ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact ih.plus (show Go table16 2 x x from rfl)

end TM17.Fork
#print axioms TM17.Fork.rules16
#print axioms TM17.Fork.rules17
#print axioms TM17.Fork.end17
#print axioms TM17.Fork.noAnswerEnd
#print axioms TM17.Fork.loop16
