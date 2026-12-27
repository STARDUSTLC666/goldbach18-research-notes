import OrbitTrim
/-! Equality of complete observation sequences preserves every physical
return, even if the initial tapes differ on unvisited cells. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace New18.Room.Orbit31
open Motion
variable {x y : FullConf} {c : Conf} {i j : ℕ}

def Sync (x y : FullConf) : Prop := ∀ t,
    (run fullStep x t).1 = (run fullStep y t).1 ∧
    (run fullStep x t).2 0 = (run fullStep y t).2 0

lemma Sync.symm (e : Sync x y) : Sync y x :=
  fun t => ⟨(e t).1.symm,(e t).2.symm⟩

lemma Sync.later (e : Sync x y) (t : ℕ) :
    Sync (run fullStep x t) (run fullStep y t) := by
  intro i
  rw [←run_add,←run_add]
  exact e _

lemma Sync.code_eq (e : Sync x y) (i : ℕ) :
    Motion.code (run fullStep x i) = Motion.code (run fullStep y i) := by
  simp only [Motion.code,(e i).1,(e i).2]

lemma Sync.delta_eq (e : Sync x y) (i : ℕ) :
    delta (run fullStep x i)=delta (run fullStep y i) := by
  rw [delta,delta,dir,dir,e.code_eq]

lemma Sync.drift_eq (e : Sync x y) (i : ℕ) : drift x i = drift y i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [drift,drift,ih,e.delta_eq]

def absolute (x : FullConf) (t : ℕ) (z : ℤ) :=
  (run fullStep x t).2 (z-drift x t)

lemma write (x : FullConf) (t : ℕ) (z : ℤ) :
    absolute x (t+1) z = if z=drift x t then (Motion.code (run fullStep x t)).1
      else absolute x t z := by
  unfold absolute
  rw [run,read,drift,show z-(drift x t+delta (run fullStep x t))+
    delta (run fullStep x t)=z-drift x t by omega]
  simp only [sub_eq_zero]

lemma Sync.cells (e : Sync x y) (z : ℤ) (t : ℕ) :
    (x.2 z=y.2 z ∧ absolute x t z=absolute y t z) ∨
    (absolute x t z=x.2 z ∧ absolute y t z=y.2 z) := by
  induction t with
  | zero => right; simp [absolute,run,drift]
  | succ t ih =>
    rw [write,write,←e.drift_eq t,←e.code_eq t]
    by_cases b : z=drift x t
    · rw [ite_eq_left b,ite_eq_left b]
      refine .inl ⟨?_,rfl⟩
      rcases ih with g|⟨h,k⟩
      · exact g.1
      rw [← h,← k]
      unfold absolute
      rw [←e.drift_eq t,b,sub_self]
      exact (e t).2
    rw [ite_eq_right b,ite_eq_right b]
    exact ih

theorem Sync.transfer (e : Sync x y) (h : Closed x i) : Closed y i := by
  have b : drift y i=0 := (e.drift_eq _).symm.trans h.2
  refine ⟨Prod.ext ?_ ?_,b⟩
  · have a := (e i).1
    rw [h.1] at a
    exact a.symm.trans (show x.1=y.1 from (e 0).1)
  funext z
  have v := e.cells z i
  unfold absolute at v
  rw [h.1,h.2,b,sub_zero] at v
  rcases v with ⟨same,now⟩|rest
  · exact now.symm.trans same
  exact rest.2

theorem Matches.sync (m : Matches x c) : Sync (readout c) x := by
  intro i
  rw [←readout_run]
  exact ⟨m.state i,m.head i⟩

theorem Matches.closed_iff (m : Matches x c) (i : ℕ) :
    Closed (readout c) i ↔ Closed x i :=
  ⟨m.sync.transfer,m.sync.symm.transfer⟩

theorem Matches.periods (m : Matches x c) (i t : ℕ) :
    Closed (readout (run step c t)) i ↔ Closed (run fullStep x t) i := by
  rw [readout_run]
  have e := m.sync.later t
  exact ⟨e.transfer,e.symm.transfer⟩

theorem Matches.returns (m : Matches x c) (i : ℕ) :
    (run step c i=c ∧ Room.drift (readout c) i=0) ↔ Closed x i := by
  rw [←m.closed_iff i,Closed,←readout_run]
  exact ⟨fun a => ⟨congrArg readout a.1,a.2⟩,
    fun a => ⟨readout_injective (m.canon i) m.canonical a.1,a.2⟩⟩

end New18.Room.Orbit31
#print axioms New18.Room.Orbit31.Sync.transfer
#print axioms New18.Room.Orbit31.Matches.closed_iff
#print axioms New18.Room.Orbit31.Matches.periods
#print axioms New18.Room.Orbit31.Matches.returns
