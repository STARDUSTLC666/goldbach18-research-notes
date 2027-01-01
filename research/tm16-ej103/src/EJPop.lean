import EJOdd
/-! A full stack step on arbitrary finite backing words. Uses the EJ
table and the preprocessing construction from the 17-state machine. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace TM103.Stack
open ZeroStart TM102.EJ TM102.EJ.S

abbrev Runs := ZeroStart.Path (tick prog)

theorem runsame {x y : Zipper S} (e : x.state = y.state)
    (left : SameBits x.back y.back) (right : SameBits x.fore y.fore) :
    view x = view y := by
  refine Prod.ext (congrArg number e) (funext fun i => ?_)
  cases i with
  | ofNat k => exact right k
  | negSucc k => exact left k

/-- Any word has a leading block ending in a possibly implicit zero. -/
theorem uncons (l : Bits) :
    ∃ k t, SameBits l (block k t) ∧ t.length ≤ l.length ∧
      (l ≠ [] → t.length < l.length) := by
  induction l with
  | nil => exact ⟨0,[],(SameBits.zeros 1).symm,le_rfl,fun h => (h rfl).elim⟩
  | cons b l ih =>
    cases b
    · exact ⟨0,l,SameBits.refl _,by simp,by simp⟩
    · obtain ⟨k,t,s,u,_⟩ := ih
      refine ⟨k+1,t,?_,by simp;omega,by simp;omega⟩
      unfold block
      rw [pad_s]
      exact s.cons _

theorem pack {l l' : Bits} (a : SameBits l l') (k : ℕ) :
    SameBits (block k l) (block k l') :=
  (a.cons false).prepend _

theorem flagEq {l r l' r' : Bits} (s a : ℕ) (h : SameBits l l') (g : SameBits r r') :
    view (flag s a l r) = view (flag s a l' r') :=
  runsame rfl ((pack h s).cons false) ((pack g a).cons true)

theorem joinR (t j : Nat) (l r : Bits) :
    ZeroStart.Path (tick prog) (yes (t+2) (j+1) l (false::r)) (Preload.start marks code 1 t (j+1) l r) := by
  change ZeroStart.Path (tick prog) ⟨K,false::block j (block (t+1) l),
    true::false::false::r⟩ _
  unfold block
  rw [pad_s true t]
  apply (right1 (show prog K true = some (false,true,D) from rfl) _ _).trans
  apply (right1 (show prog D false = some (false,true,B) from rfl) _ _).trans
  apply (left1 (show prog B false = some (false,false,C) from rfl) _ _).trans
  apply (left1 (show prog C false = some (true,false,F) from rfl) _ _).trans
  apply (right1 (show prog F false = some (true,true,F) from rfl) _ _).trans
  apply (left1 (show prog F true = some (true,false,M) from rfl) _ _).trans
  apply (left1 (show prog M true = some (true,false,G) from rfl) _ _).trans
  apply (left1 (show prog G false = some (false,false,H) from rfl) _ _).trans
  apply (back (show prog H true = some (true,false,H) from rfl) j _ _).trans
  apply (left1 (show prog H false = some (true,false,I) from rfl) _ _).trans
  apply (right1 (show prog I true = some (false,true,L) from rfl) _ _).trans
  apply (right1 (show prog L true = some (true,true,L) from rfl) _ _).trans
  apply (across (show prog L true = some (true,true,L) from rfl) j _ _).trans
  rw [pad_append]
  apply (right1 (show prog L false = some (false,true,F) from rfl) _ _).trans
  apply (left1 (show prog F true = some (true,false,M) from rfl) _ _).trans
  apply (right1 (show prog M false = some (false,true,B) from rfl) _ _).trans
  apply (right1 (show prog B true = some (true,true,B) from rfl) _ _).trans
  exact right1 (show prog B true = some (true,true,B) from rfl) _ _


theorem joinZero (s : ℕ) (l r : Bits) :
    Runs (flag s 0 (false::l) (false::r)) (flag (s+1) 1 l r) := by
  change ZeroStart.Path (tick prog) ⟨K,false::block s (false::l),true::false::false::r⟩ _
  unfold block
  apply (right1 (show prog K true = some (false,true,D) from rfl) _ _).trans
  apply (right1 (show prog D false = some (false,true,B) from rfl) _ _).trans
  apply (left1 (show prog B false = some (false,false,C) from rfl) _ _).trans
  apply (left1 (show prog C false = some (true,false,F) from rfl) _ _).trans
  apply (right1 (show prog F false = some (true,true,F) from rfl) _ _).trans
  apply (left1 (show prog F true = some (true,false,M) from rfl) _ _).trans
  apply (left1 (show prog M true = some (true,false,G) from rfl) _ _).trans
  apply (left1 (show prog G false = some (false,false,H) from rfl) _ _).trans
  apply (back (show prog H true = some (true,false,H) from rfl) s _ _).trans
  apply (left1 (show prog H false = some (true,false,I) from rfl) _ _).trans
  apply (right1 (show prog I false = some (false,true,A) from rfl) _ _).trans
  apply (right1 (show prog A true = some (true,true,A) from rfl) _ _).trans
  apply (across (show prog A true = some (true,true,A) from rfl) s _ _).trans
  rw [pad_append]
  exact right1 (show prog A false = some (false,true,K) from rfl) _ _

def outS (s k : ℕ) := if k%2=0 then s+k+1 else s+k+2
def outA (k : ℕ) := if k%2=0 then 1 else 0

/-- A zero on the right causes the preceding left block to be popped.
Even lengths emit a negative flag, odd lengths a positive flag. -/
theorem pop (s k : ℕ) (l r : Bits) :
    Runs (flag s 0 (block k l) (false::r)) (flag (outS s k) (outA k) l r) := by
  cases k with
  | zero => exact joinZero s l r
  | succ t =>
    have path := (joinR t s l r).trans (Preload.first core 1 t (s+1) l r)
    unfold outS outA
    by_cases even : (t+1)%2=0
    · rw [ite_eq_left even,ite_eq_left even]
      rw [show t%(1+1)=1 by omega,show 1-1=0 by omega,
        show s+1+1+t=s+(t+1)+1 by omega] at path
      exact path
    · rw [ite_eq_right even,ite_eq_right even]
      rw [show t%(1+1)=0 by omega,show 1-0=1 by omega] at path
      apply path.trans
      let j := s+1+1+t
      apply (reduceBound core 0 0 j l r).trans
      have endp := (testRemainder core 0 j l r).trans (readResult core _ _ _ _ _)
      rw [Nat.mod_one,Nat.sub_zero,show j+1=s+(t+1)+2 by unfold j;omega] at endp
      exact endp

end TM103.Stack
#print axioms TM103.Stack.pop
