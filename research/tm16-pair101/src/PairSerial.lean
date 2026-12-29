import PairCollision
/-! Exact behavior of two raw frames with no guard insertion. -/
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 15000
namespace TM101.Row
open ZeroStart S

def frame (n : ℕ) (r : Bits) := pad false (n-4) (true::false::true::false::r)
def serial (n : ℕ) (r : Bits) : Zipper S := ⟨N,pad false 4 [],frame n r⟩
def launch (k : ℕ) (r : Bits) := pad false k (true::false::r)

theorem readFirst (n k : ℕ) (r : Bits) (hn : 6 ≤ n) (hk : 2 ≤ k) :
    Outcome n [] (launch (k-2) r) (serial n (launch k r)) := by
  have g := row n [] (launch (k-2) r) (by omega)
  have e := runway (n-4) (pad false 4 []) (false::true::false::launch k r)
  have b : launch k r=pad false 2 (launch (k-2) r) := by
    unfold launch
    rw [pad_merge,show 2+(k-2)=k by omega]
  apply Outcome.pull g
  refine ⟨n-4+1,?_⟩
  unfold serial frame
  rw [e]
  unfold point trial
  rw [show n-2-2=n-4 by omega,←b]
  rfl

theorem readNext (p q k : ℕ) (l r : Bits) (hk : 2 ≤ k) :
    ∃ a s, Hit (k+2) (a+1) ∧ s+a+1=k+2 ∧
      ZeroStart.Path (tick prog) (printPair p q l (pad false 2 (launch (k-2) r)))
        (flag s a (history p q l) r) := by
  obtain ⟨a,s,hit,sz,t⟩ := fullTrial core (k+2) k 0 (history p q l) r (by omega) (by omega)
  refine ⟨a,s,hit,sz,ZeroStart.Path.trans ?_ t⟩
  unfold printPair launch
  rw [pad_merge,show 2+(k-2)=k by omega]
  exact ⟨k+1,runway k _ _⟩

theorem rewindBoth (p q k : ℕ) (l r : Bits) (hk : 2 ≤ k) (np : ¬ (k+2).Prime)
    (hp : p%2=1) (hq : q%2=1) (lp : 3 ≤ p) (lq : 3 ≤ q) :
    ZeroStart.Path (tick prog) (printPair p q l (pad false 2 (launch (k-2) r)))
      (settle 0 (p+q-4) l (block (k+2) r)) := by
  obtain ⟨a,s,hit,sz,t⟩ := readNext p q k l r hk
  apply t.trans
  cases a with
  | zero => exact (np (hit.prime.mpr rfl)).elim
  | succ a =>
    apply (negative s a _ _).trans
    rw [show s+a+2=k+2 by omega]
    exact collision p q _ _ hp hq lp lq

theorem trap (n k : ℕ) (r : Bits) (hn : 6 ≤ n) (he : n%2=0)
    (hk : 2 ≤ k) (np : ¬ (k+2).Prime) :
    ∃ t, Stops step (view (serial n (launch k r))) t := by
  rcases readFirst n k r hn hk with ⟨_,f⟩|⟨p,q,hp,hq,e,lo,_,g⟩
  · obtain ⟨t,u⟩ := liftPath f
    exact ⟨t,_,u,rfl⟩
  have a := odd_or_two' hp
  have b := odd_or_two' hq
  have l := hq.two_le
  have z := rewindBoth p q k [] r hk np (by omega) (by omega) lo (by omega)
  obtain ⟨t,u⟩ := liftPath (g.trans z)
  exact ⟨t,_,u,rfl⟩

theorem stopEven (n m : ℕ) (r : Bits) (hn : 6 ≤ n) (he : n%2=0) (hm : 6 ≤ m) (me : m%2=0) :
    ∃ t, Stops step (view (serial n (frame m r))) t := by
  apply trap n (m-4) (true::false::r) hn he (by omega)
  intro h
  have := odd_or_two' h
  omega

end TM101.Row
#print axioms TM101.Row.stopEven
