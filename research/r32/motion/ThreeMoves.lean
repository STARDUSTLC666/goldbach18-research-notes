import MotionTest
/-! Every word of three directions already occurs off-cycle. -/
set_option autoImplicit false
set_option maxHeartbeats 22000000
set_option maxRecDepth 20000
namespace New18.Motion

def direction (t : ℕ) : Bool :=
  let x := run step blank t
  (action x.s x.h).2.1

lemma direction_ok (t : ℕ) : move t = direction t := by
  rw [move,full_run]
  rfl

def witness (a b c : Bool) : ℕ :=
  match a,b,c with
  | true,true,true => 0
  | true,true,false => 1
  | true,false,false => 2
  | false,false,false => 3
  | false,false,true => 5
  | false,true,true => 6
  | false,true,false => 20
  | true,false,true => 145

theorem words : ∀ a b c : Bool,
    let t := witness a b c
    t ≤ 145 ∧ direction t = a ∧ direction (t+1) = b ∧ direction (t+2) = c := by
  decide +kernel

theorem all_triples (a b c : Bool) :
    ∃ t≤145, move t = a ∧ move (t+1)=b ∧ move (t+2)=c ∧ ¬alarm t := by
  obtain ⟨u,x,y,z⟩ := words a b c
  exact ⟨_,u,(direction_ok _).trans x,(direction_ok _).trans y,(direction_ok _).trans z,
    initial (u.trans (by decide))⟩

theorem checked_powers (k : ℕ) (le : k≤106) : ¬ alarm (2^k) := by
  exact initial ((Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) le).trans (by decide +kernel))
end New18.Motion
#print axioms New18.Motion.words
#print axioms New18.Motion.all_triples
#print axioms New18.Motion.checked_powers
