import FlowReverse56
set_option autoImplicit false
set_option maxHeartbeats 6400000
namespace New18.Room.Flow57
open Head Rotor34 Flow41 Orbit31 Flow54 Flow55 Flow56 Finset
variable {i j k t u a b n m r s p q L x T : ℕ}


open Flow36 Control

/-- The last outward sweep of an accepted block starts one cell left
of its origin. The proof follows only the raw counter recursion. -/
lemma dip_trial (l r : Tape) (t d : ℕ) (h : 0<d) (a : Rotor34.exit t d=0) :
    ∃ u, u+(t+d+3)=laps t d ∧ shift (trial l r t d) u= -(t:ℤ)-d-3 := by
  induction d generalizing t with
  | zero => omega
  | succ d ih =>
    obtain ⟨z,e,y⟩ := inner_uniform t 1 0 d
    have w := (Head.left (Motion.initialLeft l r t d)).next (y l r)
    rw [Rotor34.exit] at a
    rw [laps]
    split at a
    · rename_i v
      rw [ite_eq_left v]
      exact ⟨_,by show d+4+moves t 1 0 d + _ = _;omega,by rw [w.net];omega⟩
    rename_i v
    rw [ite_eq_right v]
    obtain ⟨b,hb⟩ : ∃ b,rotate t 0 d=b+1 := ⟨rotate t 0 d-1,by omega⟩
    rw [hb] at e w
    have f := w.next (Head.failTrace l r t z b)
    rw [show z+(b+1)=d by omega] at f
    obtain ⟨u,c,g⟩ := ih (t+1) (by omega) a
    refine ⟨d+4+moves t 1 0 d+(1+(t+1+(1+(1+(b+(1+z))))) )+u,by omega,?_⟩
    rw [shift_add,f.reach,f.net,g];omega

theorem dip_block (h : 2 ≤ p) (e : Free p) (q : ℕ) :
    ∃ u, 0 < u ∧ u+(p+2)=Flow36.cost p ∧ shift (pair p q) u= -1 := by
  obtain ⟨u,d,y⟩ := dip_trial [false] (rtape q) 0 (p-1) (by omega) e
  have z := Head.right (Motion.initialRight [false] (rtape q) h)
  rw [at_pair] at z
  refine ⟨p+1+u,by omega,by unfold Flow36.cost;omega,?_⟩
  rw [shift_add,z.reach,z.net,y];omega

def dir (t : ℕ) := (action (visit t).1 (visit t).2).2.1

lemma step_dir (t : ℕ) :
    pos (t+1) = pos t + if dir t then 1 else -1 := by
  rw [dir,visit,full_run]
  rfl

lemma straight (b : pos (t+n)=pos t+n) (l : t ≤ i) (h : i<t+n) : dir i=true := by
  have y := ahead t (i-t)
  have z := ahead (i+1) (t+n-(i+1))
  rw [Nat.add_sub_of_le l] at y
  rw [Nat.add_sub_of_le (show i+1≤t+n from h),step_dir] at z
  split at z
  · assumption
  omega

/-- The last left move and every subsequent right move before the
first right-block F0 can be read off from the physical row index. -/
theorem dip_slot (s : Span47.Slot r a p q) :
    ∃ i, i+1+(2*r+8)=Span47.startAt a p q ∧ dir i=false ∧
      ∀ j, i < j → j < Span47.startAt a p q → dir j=true := by
  obtain ⟨u,b,e,v⟩ := dip_block s.left s.free q
  have d := s.total
  have w : a+(u-1)+1+(2*r+8)=Span47.startAt a p q := by
    unfold Span47.startAt Flow41.gate;omega
  have g : pos (a+(u-1)+1)=(r:ℤ)-1 := by
    rw [Nat.add_assoc,Nat.sub_add_cancel b,Span47.follow s.seen,v];omega
  have f := cost_spec s.left s.free [false] (rtape q)
  rw [at_pair] at f
  have y := (f.fits (show u-1≤Flow36.cost p by omega)).1
  have z := Span47.follow s.seen (u-1)
  refine ⟨_,w,?_,?_⟩
  · rw [step_dir] at g
    split at g
    · omega
    exact Bool.not_eq_true _ |>.mp (by assumption)
  intro j l h
  have c := s.entry.head
  unfold Span47.place Blink46.loc at c
  exact straight (t:=a+(u-1)+1) (n:=2*r+8) (by rw [w,g];omega) l (by omega)

end New18.Room.Flow57
#print axioms New18.Room.Flow57.dip_trial
#print axioms New18.Room.Flow57.dip_block
#print axioms New18.Room.Flow57.dip_slot
