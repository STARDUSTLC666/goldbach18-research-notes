import PhaseJoin
/-! Remaining obligations stated at D reading one. The same rejection
of a composite left input, with q=2, also suffices to increase the row.
A source-level hypothesis below is not an implementation of that turn. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace TM17.Phase
open Split (mark)
variable {p q n : ℕ} {f : Free}

/-- The ordinary left trial and the truncated trial can return different
divisors, so demand the same action on each positive proper gate. -/
def LeftReturn (v : Free) : Prop :=
  ∀ p q a, 2≤p → 2≤q → 0<a → a<p → a+1∣p → ∀ l r,
    Run (table v) (gate p a (false::l) (one (q+1) (false::r)))
      (point (p-1) (q+1) l r)

def RightReturn (v : Free) : Prop :=
  ∀ p q, p.Prime → 2≤q → ¬q.Prime → ∀ l r,
    Run (table v) (gate q (mark q) (back p l) r) (point (p-1) (q+1) l r)

theorem rejectLeft (left : LeftReturn f) (hp : 2≤p) (hq : 2≤q)
    (bad : ¬p.Prime) (l r : Bits) :
    Run (table f) (point p q l r) (point (p-1) (q+1) l r) := by
  obtain ⟨m,g⟩ := test f hp (false::l) (one (q+1) (false::r))
  have nz : mark p≠0 := fun e => bad (m.zero.mp e)
  have le := m.proper
  exact (Run.ofGo g).trans (left _ _ _ hp hq (by omega) (by omega) m.1 l r)

theorem reject (left : LeftReturn f) (right : RightReturn f) (hp : 2≤p) (hq : 2≤q)
    (bad : ¬(p.Prime ∧ q.Prime)) (l r : Bits) :
    Run (table f) (point p q l r) (point (p-1) (q+1) l r) := by
  by_cases h : p.Prime
  · have g := (leftPrime f h hq l r).plus (test f hq (back p l) r).2
    exact (Run.ofGo g).trans (right p q h hq (fun v => bad ⟨h,v⟩) l r)
  exact rejectLeft left hp hq h l r

theorem rise (left : LeftReturn f) (hp : p.Prime) (hq : q.Prime)
    (big : 3≤q) (he : 2∣p+q) (l r : Bits) :
    Run1 (table f) (point p q l (false::false::r)) (point (p+q-1) 3 l r) := by
  obtain ⟨a,pos,ma,g⟩ := restore f hp hq big he
  have le := ma.2.1
  have rt := left (p+q) 2 a (by omega) (by omega) pos (by omega) ma.1 l r
  have cost : 0<both p q+reload p q := by unfold reload delay;omega
  exact (Run1.ofGo cost (g l r)).trans_run rt

theorem last (f : Free) (q : ℕ) (l r : Bits) :
    ∃ z, run (table f) (view (point 1 q l r)) 1=some z ∧ step (table f) z=none ∧
      z.1=4 ∧ z.2 0=true := by
  obtain ⟨x,g,stop,a,b,_⟩ := exhausted f q l r
  exact ⟨_,iterate_sound g,stop,a,b⟩

end TM17.Phase
#print axioms TM17.Phase.reject
#print axioms TM17.Phase.rise
#print axioms TM17.Phase.last
