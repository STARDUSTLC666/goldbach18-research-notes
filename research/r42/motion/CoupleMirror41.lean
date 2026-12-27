import CoupleStop41
/-! From two mirrored pairs on an arbitrary blank run, obtain the
maximal synchronized part, a fixed discrepancy set on the entire tape,
and the first disagreement of symbols. -/
set_option autoImplicit false
set_option maxHeartbeats 3900000
namespace New18.Room.Flow41
open Head Control Rotor34 Contact36 Orbit31
variable {p q k a b i : ℕ}

def square (t : ℕ) (z : ℤ) := absolute fullBlank t z
def visit (t : ℕ) := ((run fullStep fullBlank t).1,(run fullStep fullBlank t).2 0)

lemma Reached.pair_tape (v : Reached a (pair p q) k) (z : ℤ) :
    square a z=(fullPair p q).2 (z-k) := by
  rw [square,v.bit,←readout_pair];rfl

lemma Reached.second (v : Reached a (pair p q) k) (hp : 2≤p) (h : Free p) :
    Reached (a+gate p) (rightBlock p q) (k+p+2:ℤ) ∧
    ∀ z, square (a+gate p) z=square a z := by
  have y := v.follow (to_second hp h q)
  rw [←add_assoc] at y
  refine ⟨y,?_⟩
  intro z
  rw [v.pair_tape,square,y.bit,right_cell,show z-((k:ℤ)+p+2)+p+2=z-k by omega]

lemma Reached.restore (v : Reached a (pair p q) k)
    (hp : 2≤p) (hq : 2≤q) (f : ¬Flow40.tests p q) :
    Reached (a+delay p q) (reset p q) (k-2:ℤ) ∧
    ∀ z, square (a+delay p q) z=square a z := by
  have y := v.follow (reset_box hp hq f)
  rw [show (k:ℤ)+ -2=k-2 by omega] at y
  refine ⟨y,?_⟩
  intro z
  rw [v.pair_tape,square,y.bit,show z-((k:ℤ)-2)=z-k+2 by omega,reset_cell]

structure Twin (k p q a b : ℕ) : Prop where
  left : Reached a (pair q p) k
  right : Reached b (rightBlock p q) (k+p+2:ℤ)
  reject : ¬Free q
  enough : 2≤q

lemma Twin.mask (s : Twin k p q a b) (z : ℤ) :
    ¬agree fullBlank a b (p+2:ℤ) z ↔ stripe p q (z-k) := by
  change square a z≠square b (z+((p:ℤ)+2)) ↔ _
  rw [s.left.pair_tape,square,s.right.bit,show z+((p:ℤ)+2)-(k+p+2)=z-k by omega]
  exact initial_diff p q _

lemma Twin.clear (s : Twin k p q a b) (l : i<lag q) :
    agree fullBlank a b (p+2:ℤ) (drift fullBlank (a+i)) := by
  rw [s.left.later]
  by_contra h
  have w := (s.mask _).mp h
  have v := (blocked_left s.enough s.reject p).2 i l
  unfold stripe at w
  omega

theorem Twin.aligned (s : Twin k p q a b) (l : i≤lag q) :
    Aligned fullBlank a b (p+2:ℤ) i := by
  apply align
  · rw [s.left.full,s.right.full];rfl
  · rw [s.left.place,s.right.place];omega
  intro j h
  exact s.clear (by omega)

theorem Twin.fixed (s : Twin k p q a b) (l : i≤lag q) (z : ℤ) :
    square (a+i) z≠square (b+i) (z+p+2) ↔ stripe p q (z-k) := by
  rw [add_assoc,←s.mask]
  exact not_congr ((s.aligned l).tape z)

theorem Twin.synchronized (s : Twin k p q a b) (l : i<lag q) :
    visit (a+i)=visit (b+i) ∧
    Motion.code (run fullStep fullBlank (a+i))=Motion.code (run fullStep fullBlank (b+i)) ∧
    pos (b+i)=pos (a+i)+p+2 := by
  have u := s.aligned l.le
  refine ⟨Prod.ext u.state (u.symbol.mpr (s.clear l)),u.action_eq (s.clear l),?_⟩
  rw [←Mark33.blank_drift,←Mark33.blank_drift,u.head,add_assoc]

theorem Twin.fork (s : Twin k p q a b) :
    visit (a+lag q)=(.D,false) ∧ visit (b+lag q)=(.D,true) ∧
    pos (a+lag q)=k-2 ∧ pos (b+lag q)=k+p ∧
    (run step blank (a+lag q+1)).s=.O ∧ (run step blank (b+lag q+1)).s=.Q := by
  have f := s.left.follow (blocked_left s.enough s.reject p).1
  have g := s.right.follow (rewind_end (ltape p) (z 2) s.enough s.reject).1
  refine ⟨f.stamp,g.stamp,by rw [f.head];omega,by rw [g.head];omega,?_,?_⟩
  · rw [run,f.config];rfl
  rw [run,g.config];rfl

end New18.Room.Flow41
#print axioms New18.Room.Flow41.Twin.synchronized
#print axioms New18.Room.Flow41.Twin.fixed
#print axioms New18.Room.Flow41.Twin.fork
