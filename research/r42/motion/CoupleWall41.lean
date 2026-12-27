import CoupleLaw41
/-! Fixed displacement four. Every failure forces two disjoint complete
sweep windows; every single right-heavy P observation forces such a pair.
Chronology includes the final right-heavy tape and the unit entry. -/
set_option autoImplicit false
set_option maxHeartbeats 4300000
namespace New18.Room.Flow41
open Head Rotor34
variable {k t a b : ℕ}

def triples (k : ℕ) (z : ℤ) :=
  ((k:ℤ)-4≤z ∧ z≤k-2) ∨ (3*(k:ℤ)+4≤z ∧ z≤3*k+6)

structure Copy (k a b d : ℕ) : Prop where
  disjoint : a+d<b
  start : pos a=k ∧ pos b=k+4
  steps : ∀ i<d, visit (a+i)=visit (b+i) ∧
    Motion.code (run fullStep fullBlank (a+i))=Motion.code (run fullStep fullBlank (b+i)) ∧
    pos (b+i)=pos (a+i)+4
  difference : ∀ i≤d, ∀ z, square (a+i) z≠square (b+i) (z+4) ↔ triples k z
  changed : ∀ i≤d, ∀ z, square (a+i) z=square a z ↔ square (b+i) (z+4)=square b (z+4)
  restored : ∀ z, square (a+d) z=square a z ∧ square (b+d) z=square b z
  fork : visit (a+d)=(.D,false) ∧ visit (b+d)=(.D,true) ∧
    pos (a+d)=k-2 ∧ pos (b+d)=k+2 ∧
    (run step blank (a+d+1)).s=.O ∧ (run step blank (b+d+1)).s=.Q
  last : tilted (b+d+10) ∧ ∀ j, tilted j → j≤b+d+10
  lock : Reached (b+d+18) (pair 1 (2*k+3)) k

lemma last_tilt (h : Broken k) :
    tilted (point k 2) ∧ ∀ j, tilted j → j≤point k 2 := by
  refine ⟨(profile h _).mpr ⟨2,le_rfl,by omega,rfl⟩,?_⟩
  intro j u
  obtain ⟨p,x,y,rfl⟩ := (profile h _).mp u
  rcases eq_or_lt_of_le x with rfl|l
  · exact le_rfl
  have := ordered h (by omega : p≤2*k+2) le_rfl l
  omega

theorem copied (h : Broken k) :
    Copy k (atRow k (2*k+2)) (late k 2) (lag (2*k+2)) := by
  have lo := Contact36.not_early h
  obtain ⟨s,e,f,g,u⟩ := twins h (p:=2) (q:=2*k+2) (by omega) le_rfl (by omega) free_two
  have r : late k 2+lag (2*k+2)+10=point k 2 := by
    have m := (snapshots h (p:=2) le_rfl (by omega)).remaining
    omega
  refine ⟨by omega,⟨s.left.head,by rw [s.right.head];omega⟩,?_,?_,?_,s.repaired,?_,?_,?_⟩
  · intro i l
    obtain ⟨x,y,z⟩ := s.synchronized l
    exact ⟨x,y,by omega⟩
  · intro i l z
    rw [show z+4=z+(2:ℕ)+2 by omega,s.fixed l]
    unfold stripe triples;omega
  · intro i l z
    have d := (s.aligned l).changes z
    rw [show z+(((2:ℕ):ℤ)+2)=z+4 by omega] at d;exact d
  · obtain ⟨x,y,z,t,v,w⟩ := s.fork
    exact ⟨x,y,z,by omega,v,w⟩
  · rw [r];exact last_tilt h
  rw [show late k 2+lag (2*k+2)+18=atRow k 1 by omega]
  exact entered h (by omega) le_rfl (by omega)

theorem forced_by_shape (v : tilted t) :
    ∃ k a b d, Copy k a b d ∧ k+2≤pos t ∧ pos t≤2*k+2 ∧
      ∀ z : ℤ, square t z=decide ((k:ℤ)≤z ∧ z≤3*k+6) := by
  obtain ⟨r,h,p,l,u,rfl⟩ := (locations t).mp v
  have z := (snapshots h l (by omega)).tape
  exact ⟨r,_,_,_,copied h,by rw [z.2.1];omega,by rw [z.2.1];omega,z.2.2⟩

end New18.Room.Flow41
#print axioms New18.Room.Flow41.copied
#print axioms New18.Room.Flow41.forced_by_shape
