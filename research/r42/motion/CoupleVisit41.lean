import CoupleInvariant41
/-! A single long P tape recurs at every interior position if the
row fails. Its head location and the two consecutive local writes are
specified at once. -/
set_option autoImplicit false
set_option maxHeartbeats 4600000
namespace New18.Room.Flow41
open Head Rotor34 Orbit31
variable {k p q a b : ℕ}

def point (k p : ℕ) := atRow k p+delay p (other k p)+(p+4)

structure Snapshot (k p : ℕ) : Prop where
  before : atRow k p<point k p
  remaining : point k p+(p+6)=atRow k (p-1)
  fill : visit (point k p-1)=(.C,false)
  old : pos (point k p-1)=k+p+1
  tape : intact k p (point k p)
  gap : ∀ z, square (point k p+1) z=decide ((k:ℤ)≤z ∧ z≤3*k+6 ∧ z≠k+p)

theorem snapshots (h : Broken k) (hp : 2≤p) (b : p≤2*k+2) : Snapshot k p := by
  let q := other k p
  have e : p+q=2*k+4 := by unfold q other;omega
  have t : 2≤q := by omega
  have v := entered h e (by omega) t
  have w := (v.restore hp t (missed h e hp t)).1
  have g := w.follow (advance_gap p q)
  have f := w.follow (fill_gap p q)
  rw [show (k:ℤ)-2+(p+2)=k+p by omega] at f
  have s : intact k p (point k p) := whole e f
  have z : point k p-1=atRow k p+delay p q+(p+3) := by unfold point q;omega
  refine ⟨by unfold point;omega,?_,by rw [z];exact g.stamp,?_,s,?_⟩
  · rw [row_ends h e hp t]
    change atRow k p+delay p q+(p+4)+_=_
    omega
  · rw [z,g.head];omega
  intro x
  unfold square
  rw [write,Mark33.blank_drift,s.2.1]
  by_cases y : x=(k:ℤ)+p
  · rw [ite_eq_left y,Motion.code]
    obtain ⟨r,l⟩ := Prod.mk.inj s.1
    simp [r,l,y,action]
  rw [ite_eq_right y]
  have f0 := s.2.2 x
  unfold square at f0
  rw [f0,decide_eq_decide]
  omega

theorem ordered (h : Broken k) (b : p≤2*k+2) (v : 2≤q) (z : q<p) :
    point k p+(p+6)<point k q := by
  rw [(snapshots h (by omega) b).remaining]
  exact lt_of_le_of_lt (row_earlier (by omega)) (snapshots h v (by omega)).before

lemma identifies (h : Broken k) (hp : 2≤p) (e : p+q=2*k+4) (hq : 2≤q)
    (x : run fullStep fullBlank a=bar p q) :
    a=point k p := by
  have r : ¬Rotor34.Pass (p-1) (q+1) := by
    rintro ⟨i,j,u,v,w,d,f,g⟩
    exact h.2 ⟨i,j,u,v,by omega,by omega,f,g⟩
  have t (n : ℕ) (v : run fullStep fullBlank n=bar p q) :
      n+(p+6)+Flow40.march (p-1) (q+1)=Flow40.clock (k+1) := by
    have y : run fullStep fullBlank (n+(p+6))=fullPair (p-1) (q+1) := by
      rw [run_add,v,←solid_read,←readout_run,after_solid hp,readout_pair]
    apply Flow40.unit_time h
    rw [run_add,(full_pair_iff _ _ _).mp y,Flow40.exhausted (by omega) (by omega) r,
      show p-1+(q+1)-1=2*k+3 by omega]
  have := t a x
  have := t _ (read_whole e (snapshots h hp (by omega)).tape)
  omega

theorem exact (hp : 2≤p) (b : p≤k+2) :
    intact k p a ↔ Broken k ∧ a=point k p := by
  have e : p+other k p=2*k+4 := by unfold other;omega
  constructor
  · intro v
    have c := read_whole e v
    have h := bar_crossed c hp e (by omega)
    exact ⟨h,identifies h hp e (by omega) c⟩
  rintro ⟨h,rfl⟩
  exact (snapshots h hp (by omega)).tape

end New18.Room.Flow41
#print axioms New18.Room.Flow41.snapshots
#print axioms New18.Room.Flow41.ordered
#print axioms New18.Room.Flow41.exact
