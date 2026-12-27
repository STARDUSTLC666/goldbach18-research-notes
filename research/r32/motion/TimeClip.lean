import OrbitTrim
import MoveRuns
/-! Exact simulation in a fixed, possibly asymmetric, physical interval.
Only the prefix up to the specified time must stay inside the interval. -/
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace New18.Room.Time32
open Motion Orbit31

structure Windowed (x : FullConf) (n m : ℕ) (c : Conf) : Prop where
  canonical : Canonical c
  width : ∀ i ≤ n, (run step c i).l.length+(run step c i).r.length+1 ≤ m
  state : ∀ i ≤ n, (run step c i).s = (run fullStep x i).1
  head : ∀ i ≤ n, (run step c i).h = (run fullStep x i).2 0

variable {x : FullConf} {n m : ℕ} {c : Conf} {a u : ℤ}

theorem Windowed.dir (h : Windowed x n m c) (i : ℕ) (hi : i ≤ n) :
    goDir (run step c i) = Motion.dir (run fullStep x i) := by
  rw [goDir,h.state i hi,h.head i hi]
  rfl

theorem Windowed.drift (h : Windowed x n m c) (i : ℕ) (hi : i ≤ n) :
    Room.drift (readout c) i = Room.drift x i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Room.drift,Room.drift,ih (by omega),←readout_run]
    have e : Motion.dir (readout (run step c i))=Motion.dir (run fullStep x i) :=
      h.dir i (by omega)
    rw [delta,e]
    rfl

def crop (a : ℤ) (m : ℕ) (u : ℤ) (x : FullConf) : FullConf :=
  (x.1,fun j => if a ≤ u+j ∧ u+j<a+m then x.2 j else false)

def sampleAt (a : ℤ) (m : ℕ) (u : ℤ) (x : FullConf) : Conf :=
  R x.1 (sample (fun i => x.2 (-↑i-1)) (u-a).toNat)
    (x.2 0 :: sample (fun i => x.2 (↑i+1)) (a+m-u-1).toNat)

theorem sample_canonical (a : ℤ) (m : ℕ) (u : ℤ) (x : FullConf) :
    Canonical (sampleAt a m u x) := ⟨norm_twice _,norm_twice _⟩

private lemma sample_bound (f : ℕ → Bool) (r : ℕ) : (norm (sample f r)).length ≤ r := by
  induction r generalizing f with
  | zero => exact le_rfl
  | succ r ih =>
    have bound (b : Bool) (l : Tape) : (push b l).length ≤ l.length+1 := by
      cases b <;> cases l <;> simp [push]
    change (push (f 0) (norm (sample (fun i => f (i+1)) r))).length ≤ r+1
    exact (bound _ _).trans (Nat.succ_le_succ (ih _))

theorem sample_width (ok : a ≤ u ∧ u<a+m) (x : FullConf) :
    (sampleAt a m u x).l.length+(sampleAt a m u x).r.length+1 ≤ m := by
  have l := sample_bound (fun i => x.2 (-↑i-1)) (u-a).toNat
  have r := sample_bound (fun i => x.2 (↑i+1)) (a+m-u-1).toNat
  change (norm (sample (fun i => x.2 (-↑i-1)) (u-a).toNat)).length+
    (norm (sample (fun i => x.2 (↑i+1)) (a+m-u-1).toNat)).length+1 ≤ m
  omega

theorem sample_readout (ok : a ≤ u ∧ u<a+m) (x : FullConf) :
    readout (sampleAt a m u x)=crop a m u x := by
  refine Prod.ext rfl ?_
  funext j
  change cell (sampleAt a m u x) j = if a ≤ u+j ∧ u+j<a+m then x.2 j else false
  rcases lt_trichotomy j 0 with l|e|g
  · let i := (-j-1).toNat
    have f : j= -(i:ℤ)-1 := by unfold i; omega
    rw [f,cell_left]
    change halfRead (norm (sample (fun k => x.2 (-↑k-1)) (u-a).toNat)) i = _
    rw [norm_read,sample_read]
    congr 1
    exact propext (by omega)
  · subst j
    rw [ite_eq_left (by omega)]
    rfl
  let i := (j-1).toNat
  have f : j=(i:ℤ)+1 := by unfold i;omega
  rw [f,cell_right]
  change halfRead (norm (sample (fun k => x.2 (↑k+1)) (a+m-u-1).toNat)) i = _
  rw [norm_read,sample_read]
  congr 1
  exact propext (by omega)

theorem crop_step (ok : a ≤ u ∧ u<a+m) (x : FullConf) :
    fullStep (crop a m u x)=crop a m (u+delta x) (fullStep x) := by
  have h : (crop a m u x).2 0=x.2 0 := by simp only [crop,add_zero,ite_eq_left ok]
  have v : Motion.code (crop a m u x)=Motion.code x := by rw [Motion.code,h];rfl
  apply Prod.ext
  · exact congrArg (fun z : Bool × Bool × State => z.2.2) v
  funext j
  have e : delta (crop a m u x)=delta x := by rw [delta,Motion.dir,v];rfl
  rw [read,e,v]
  change (if j+delta x=0 then (Motion.code x).1 else
      if a ≤ u+(j+delta x) ∧ u+(j+delta x)<a+m then x.2 (j+delta x) else false) =
    if a ≤ u+delta x+j ∧ u+delta x+j<a+m then (fullStep x).2 j else false
  rw [read,show u+delta x+j=u+(j+delta x) by omega]
  by_cases eq : j+delta x=0
  · simp only [eq,add_zero,ite_eq_left ok,↓reduceIte]
  simp only [ite_eq_right eq]

theorem sample_run (safe : ∀ i ≤ n, a ≤ drift x i ∧ drift x i < a+(m:ℤ))
    (i : ℕ) (hi : i ≤ n) :
    run step (sampleAt a m 0 x) i = sampleAt a m (drift x i) (run fullStep x i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [run,ih (by omega)]
    apply readout_injective (canonical_step (sample_canonical _ _ _ _)) (sample_canonical _ _ _ _)
    rw [readout_step,sample_readout (safe i (by omega)),crop_step (safe i (by omega)),
      sample_readout (safe (i+1) hi),drift,run]

theorem clip_prefix (x : FullConf) (n m : ℕ) (a : ℤ)
    (safe : ∀ i ≤ n, a ≤ drift x i ∧ drift x i < a+(m:ℤ)) :
    ∃ c : Conf, Windowed x n m c := by
  refine ⟨sampleAt a m 0 x,sample_canonical _ _ _ _,?_,?_,?_⟩
  · intro i hi
    rw [sample_run safe i hi]
    exact sample_width (safe i hi) _
  · intro i hi
    rw [sample_run safe i hi];rfl
  intro i hi
  rw [sample_run safe i hi];rfl

end New18.Room.Time32
#print axioms New18.Room.Time32.sample_run
#print axioms New18.Room.Time32.clip_prefix
#print axioms New18.Room.Time32.Windowed.dir
#print axioms New18.Room.Time32.Windowed.drift
