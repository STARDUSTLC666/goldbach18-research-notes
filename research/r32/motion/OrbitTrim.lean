import OrbitClip
/-! Finite canonical representatives of physical cycles with the entire
future state, symbol, direction and displacement sequences preserved. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace New18.Room.Orbit31
variable {x : FullConf} {p r : ℕ} {c : Conf}

structure Matches (x : FullConf) (c : Conf) : Prop where
  canon : ∀ i, Canonical (run step c i)
  state : ∀ i, (run step c i).s = (run fullStep x i).1
  head : ∀ i, (run step c i).h = (run fullStep x i).2 0

theorem Matches.canonical (m : Matches x c) : Canonical c := m.canon 0

theorem Matches.code (m : Matches x c) (i : ℕ) :
    Motion.code (run fullStep (readout c) i) = Motion.code (run fullStep x i) := by
  rw [←readout_run]
  change action (run step c i).s (run step c i).h = _
  rw [m.state,m.head]
  rfl

theorem Matches.dir (m : Matches x c) (i : ℕ) :
    Motion.dir (run fullStep (readout c) i) = Motion.dir (run fullStep x i) := by
  rw [Motion.dir,m.code]
  rfl

theorem Matches.drift (m : Matches x c) (i : ℕ) :
    Room.drift (readout c) i = Room.drift x i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Room.drift,Room.drift,ih,delta,m.dir];rfl

theorem Matches.swings (m : Matches x c) (i : ℕ) :
    Motion.swings (run fullStep (readout c) i) ↔ Motion.swings (run fullStep x i) := by
  change Motion.alt (Motion.dir (run fullStep (readout c) i))
    (Motion.dir (run fullStep (readout c) (i+1)))
    (Motion.dir (run fullStep (readout c) (i+2)))
    (Motion.dir (run fullStep (readout c) (i+3))) ↔ _
  rw [m.dir,m.dir,m.dir,m.dir]
  rfl

theorem Matches.locked (m : Matches x c) (i : ℕ) :
    Locked (run fullStep (readout c) i) ↔ Locked (run fullStep x i) := by
  rw [locked_iff,locked_iff]
  exact m.swings i

theorem finite_run (safe : ∀ i, inside r (drift x i)) (i : ℕ) :
    readout (run step (finite r x) i) = clip r (drift x i) (run fullStep x i) := by
  rw [readout_run,finite_readout,clipped_run safe]

theorem finite_matches (safe : ∀ i, inside r (drift x i)) : Matches x (finite r x) := by
  refine ⟨canon r x,?_,?_⟩
  · intro i
    exact congrArg Prod.fst (finite_run safe i)
  intro i
  exact (congrFun (congrArg Prod.snd (finite_run safe i)) 0).trans (head (safe i) _)

theorem finite_return (safe : ∀ i, inside r (drift x i)) (h : Closed x p) :
    run step (finite r x) p = finite r x := by
  apply readout_injective (canon r x p) (canon r x 0)
  rw [finite_run safe,h.1,h.2,run,finite_readout]

theorem trim_any {x : FullConf} {p : ℕ} (hp : 0<p) (h : Closed x p) :
    ∃ c : Conf, run step c p = c ∧ Matches x c :=
  ⟨finite p x,finite_return (confined hp h) h,finite_matches (confined hp h)⟩

theorem trim {x : FullConf} {p : ℕ} (hp : 0<p) (h : Closed x p)
    (ho : x.1 = .O) (hb : x.2 (-1)=false) :
    ∃ l r : Tape, run step (R .O (false::l) r) p = R .O (false::l) r := by
  have v := finite_return (confined hp h) h
  cases p with
  | zero => omega
  | succ p =>
    have e : finite (p+1) x = R .O (false :: sample (fun i => x.2 (-↑(i+1:ℕ)-1)) p)
        (x.2 0 :: sample (fun i => x.2 (↑i+1)) (p+1)) := by
      unfold finite
      rw [ho,sample]
      change R .O (x.2 (-1) :: _) _ = _
      rw [hb]
    rw [e] at v
    exact ⟨_,_,v⟩

end New18.Room.Orbit31
#print axioms New18.Room.Orbit31.Matches.drift
#print axioms New18.Room.Orbit31.Matches.locked
#print axioms New18.Room.Orbit31.trim_any
#print axioms New18.Room.Orbit31.trim
