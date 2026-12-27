import ReturnRank
import OrbitTrim
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace New18.Room.Orbit31
open Motion
variable {x : FullConf} {p : ℕ} {c : Conf}

theorem rotate_cycle (h : Closed x p) (j : ℕ) : Closed (run fullStep x j) p := by
  constructor
  · rw [←run_add,Nat.add_comm,run_add,h.1]
  have e := drift_join x j p
  rw [Nat.add_comm,drift_join,h.1,h.2] at e
  omega

theorem changes (hp : 0<p) (h : Closed x p) (d : Bool) :
    ∃ t, dir (run fullStep x t) ≠ d := by
  by_contra! no
  have e (i : ℕ) : drift x i=(i:ℤ)*(if d then 1 else -1) := by
    induction i with
    | zero => simp [drift]
    | succ i ih => rw [drift,ih,delta,no,Nat.cast_succ,add_mul,one_mul]
  have z := h.2
  rw [e] at z
  cases d <;> simp at z <;> omega

theorem Matches.moves (m : Matches x c) (hp : 0<p) (h : Closed x p) : NoPort.Both c := by
  rintro _ ⟨i,rfl⟩ d
  obtain ⟨j,v⟩ := changes hp (rotate_cycle h i) d
  refine ⟨j,?_⟩
  rw [←run_add,←m.dir,←readout_run] at v
  rw [←run_add]
  exact v

theorem back_lock (hp : 0<p) (h : Closed x p) (t : ℕ)
    (e : swings (run fullStep x t)) : Locked x := by
  have v := propagate e (p*t-t)
  have z : t≤p*t := Nat.le_mul_of_pos_left _ hp
  rw [←run_add,Nat.add_sub_of_le z,h.repeat_run] at v
  exact (locked_iff x).mpr v


theorem away_lock (hp : 0<p) (h : Closed x p) (avoid : ∀ i, (run fullStep x i).1 ≠ .O) :
    Locked x := by
  obtain ⟨c,_,m⟩ := trim_any hp h
  have a : NoPort.Away c := by
    refine ⟨?_,m.moves hp h⟩
    rintro _ ⟨i,rfl⟩
    rw [m.state]
    exact avoid i
  obtain ⟨_,⟨i,rfl⟩,v⟩ := a.leads m.canonical
  rw [readout_run,m.swings] at v
  exact back_lock hp h i v

lemma enter_O (x : FullConf) (e : (fullStep x).1=.O) : (fullStep x).2 (-1)=false := by
  have law (s : State) : ∀ a, (action s a).2.2=.O → action s a=(false,true,.O) := by
    cases s <;> decide +kernel
  simp [fullStep,law x.1 (x.2 0) e]

theorem cut_cycle (hp : 0<p) (h : Closed x p) (no : ¬Locked x) :
    ∃ l r : Tape, run step (R .O (false::l) r) p = R .O (false::l) r := by
  by_cases u : ∀ i, (run fullStep x i).1 ≠ .O
  · exact (no (away_lock hp h u)).elim
  push Not at u
  obtain ⟨i,e⟩ := u
  have g := rotate_cycle h i
  refine trim hp g e ?_
  have z : fullStep (run fullStep (run fullStep x i) (p-1))=run fullStep x i := by
    change run fullStep (run fullStep x i) (p-1+1)=_
    rw [Nat.sub_add_cancel hp,g.1]
  have v := enter_O (run fullStep (run fullStep x i) (p-1)) (by rw [z,e])
  rwa [z] at v

end New18.Room.Orbit31
#print axioms New18.Room.Orbit31.away_lock
#print axioms New18.Room.Orbit31.cut_cycle
