import RoomCycle
/-! Clipping an arbitrary two-sided tape in fixed physical coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace New18.Room.Orbit31
open Motion
variable {x : FullConf} {r p i : ℕ} {a : ℤ}

def inside (r : ℕ) (j : ℤ) := -(r:ℤ) ≤ j ∧ j ≤ r
instance (r : ℕ) (j : ℤ) : Decidable (inside r j) := by
  unfold inside
  infer_instance

def clip (r : ℕ) (a : ℤ) (x : FullConf) : FullConf :=
  (x.1,fun j => if inside r (a+j) then x.2 j else false)

lemma head (h : inside r a) (x : FullConf) : (clip r a x).2 0 = x.2 0 := by
  simp only [clip,add_zero,ite_eq_left h]

lemma code_clip (h : inside r a) (x : FullConf) :
    Motion.code (clip r a x) = Motion.code x := by
  rw [Motion.code,head h]
  rfl

lemma clip_step (h : inside r a) (x : FullConf) :
    fullStep (clip r a x) = clip r (a+delta x) (fullStep x) := by
  apply Prod.ext
  · exact congrArg (fun z : Bool × Bool × State => z.2.2) (code_clip h x)
  funext j
  have e : delta (clip r a x) = delta x := by rw [delta,dir,code_clip h];rfl
  rw [read,e,code_clip h]
  change (if j+delta x=0 then (Motion.code x).1 else
      if inside r (a+(j+delta x)) then x.2 (j+delta x) else false) =
    if inside r (a+delta x+j) then (fullStep x).2 j else false
  rw [read,show a+delta x+j=a+(j+delta x) by omega]
  by_cases v : j+delta x=0
  · simp only [v,add_zero,ite_eq_left h,↓reduceIte]
  simp only [ite_eq_right v]

theorem clipped_run (safe : ∀ i, inside r (drift x i)) (t : ℕ) :
    run fullStep (clip r 0 x) t = clip r (drift x t) (run fullStep x t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run,ih,clip_step (safe t),run,drift]

lemma drift_range (x : FullConf) (i : ℕ) : inside i (drift x i) := by
  unfold inside
  induction i with
  | zero => simp [drift]
  | succ i ih =>
    rw [drift,delta]
    split <;> omega

theorem confined (hp : 0<p) (h : Closed x p) : ∀ i, inside p (drift x i) := by
  have b (i : ℕ) (hi : i≤p) : -(p:ℤ) ≤ drift x i ∧ drift x i < -(p:ℤ)+(↑(p+p+1:ℕ):ℤ) := by
    have v := drift_range x i
    unfold inside at v
    omega
  intro i
  have := h.repeat_band hp b i
  unfold inside
  omega

def sample (f : ℕ → Bool) : ℕ → Tape
  | 0 => []
  | n+1 => f 0 :: sample (fun i => f (i+1)) n

def finite (r : ℕ) (x : FullConf) : Conf :=
  R x.1 (sample (fun i => x.2 (-↑i-1)) r) (x.2 0 :: sample (fun i => x.2 (↑i+1)) r)

lemma sample_read (f : ℕ → Bool) (r i : ℕ) :
    halfRead (sample f r) i = if i<r then f i else false := by
  induction r generalizing f i with
  | zero => simp [sample,halfRead]
  | succ r ih =>
    cases i with
    | zero => rfl
    | succ i =>
      change halfRead (sample (fun j => f (j+1)) r) i = _
      rw [ih]
      simp

lemma norm_read (l : Tape) (i : ℕ) : halfRead (norm l) i = halfRead l i := by
  have zero (t : Tape) : halfRead t 0=t.headD false := by cases t <;> rfl
  have suc (t : Tape) (j : ℕ) : halfRead t (j+1)=halfRead t.tail j := by
    cases t <;> simp [halfRead]
  induction i generalizing l with
  | zero => rw [zero,nh,zero]
  | succ i ih => rw [suc,nt,ih,suc]

lemma norm_twice (l : Tape) : norm (norm l) = norm l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have a (t : Tape) (e : norm t=t) : norm (push b t)=push b t := by
      have g : norm (b::t) = push b t := by
        change push b (norm t) = _
        rw [e]
      cases b <;> cases t <;> exact g
    exact a (norm l) ih

theorem canon (r : ℕ) (x : FullConf) (t : ℕ) :
    Canonical (run step (finite r x) t) := by
  induction t with
  | zero => exact ⟨norm_twice _,norm_twice _⟩
  | succ t ih => exact canonical_step ih

theorem finite_readout (r : ℕ) (x : FullConf) : readout (finite r x) = clip r 0 x := by
  refine Prod.ext rfl ?_
  funext j
  change cell (finite r x) j = if inside r (0+j) then x.2 j else false
  rw [zero_add]
  rcases lt_trichotomy j 0 with l|e|g
  · let i := (-j-1).toNat
    have f : j= -(i:ℤ)-1 := by unfold i; omega
    rw [f,cell_left]
    change halfRead (norm (sample (fun k => x.2 (-↑k-1)) r)) i = _
    rw [norm_read,sample_read]
    congr 1
    exact propext (by unfold inside; omega)
  · subst j
    rw [ite_eq_left (by unfold inside;omega)]
    rfl
  · let i := (j-1).toNat
    have f : j=(i:ℤ)+1 := by unfold i;omega
    rw [f,cell_right]
    change halfRead (norm (sample (fun k => x.2 (↑k+1)) r)) i = _
    rw [norm_read,sample_read]
    congr 1
    exact propext (by unfold inside;omega)

end New18.Room.Orbit31
#print axioms New18.Room.Orbit31.confined
#print axioms New18.Room.Orbit31.clipped_run
#print axioms New18.Room.Orbit31.finite_readout
