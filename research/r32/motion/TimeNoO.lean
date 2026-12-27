import TimeM
import TimeTurn
set_option autoImplicit false
set_option maxHeartbeats 4400000
namespace New18.Room.Time32
open Motion NoPort
variable {x : FullConf} {n m t j k : ℕ} {c y : Conf} {a : ℤ}

structure Gap (x : FullConf) (c : Conf) (n m t : ℕ) (a : ℤ) : Prop where
  w : Windowed x n m c
  safe : ∀ i ≤ n, a ≤ drift x i ∧ drift x i < a+(m:ℤ)
  free : ∀ i ≤ n, ¬swings (run fullStep x i)
  miss : ∀ i, t ≤ i → i ≤ n → (run step c i).s ≠ .O

lemma dq_step (v : (step y).s≠.O) (f : y.s=.D ∨ y.s=.Q) :
    ((step y).s=.D ∨ (step y).s=.Q) ∧ goDir y=false := by
  cases e : y.h <;> rcases f with h|h <;> simp [step,goDir,e,h,action] at v ⊢

lemma Gap.noD (g : Gap x c n m t a) (lo : t≤j) (b : j+m≤n) :
    (run step c j).s ≠ .D := by
  intro e
  have r (i : ℕ) (h : i≤m) : (run step c (j+i)).s=.D ∨ (run step c (j+i)).s=.Q := by
    induction i with
    | zero => exact .inl e
    | succ i ih => exact (dq_step (y:=run step c (j+i))
        (g.miss (j+i+1) (by omega) (by omega)) (ih (by omega))).1
  obtain ⟨i,hi,u⟩ := changes g.w g.safe b false
  exact u (dq_step (y:=run step c (j+i)) (g.miss (j+i+1) (by omega) (by omega))
    (r i hi.le)).2

lemma Gap.noM (g : Gap x c n m t a) (lo : t≤j) (b : j+limitM m+m≤n) :
    ¬((run step c j).s=.M ∧ (run step c j).h=false) := by
  rintro ⟨s,h⟩
  obtain ⟨i,hi,q⟩ := fastM (canon g.w.canonical ⟨j,rfl⟩) (g.w.width j (by omega)) s h
  rcases q with f|f
  · apply g.noD (j:=j+i) (by omega) (by omega)
    rw [run_add];exact f
  obtain ⟨r,_,u⟩ := changes g.w g.safe (t:=j+i) (by omega) false
  apply u
  rw [add_assoc,run_add]
  exact f r

lemma Gap.rank (g : Gap x c n m t a) (lo : t≤j) (b : j+1+limitM m+m≤n) :
    level (run step c (j+1)).s≤level (run step c j).s ∧
    (level (run step c (j+1)).s=level (run step c j).s →
      goDir (run step c j)=pole (run step c j).s ∧
       pole (run step c (j+1)).s=pole (run step c j).s) := by
  have f : ¬((run step c j).s=.F ∧ (run step c j).h=false) := by
    rintro ⟨s,h⟩
    cases e : (run step c (j+1)).h
    · apply g.noM (j:=j+1) (by omega) b
      exact ⟨by rw [run];simp [step,s,h,action],e⟩
    exact g.free j (by omega) (hit_window g.w (by omega) s h e)
  have h (u : Conf) : (step u).s=(action u.s u.h).2.2 := by
    unfold step
    cases action u.s u.h with
    | mk w d => cases d with
      | mk d v => cases d <;> rfl
  rw [run,h]
  exact ranks _ _ (g.miss _ lo (by omega)) (g.noM lo (by omega)) f

lemma Gap.decrease (g : Gap x c n m t a) (lo : t≤j) (b : j+m+limitM m+m≤n) :
    ∃ i<m, level (run step c (j+i+1)).s < level (run step c j).s := by
  have r (i : ℕ) (hi : i≤m) : level (run step c (j+i)).s < level (run step c j).s ∨
      (level (run step c (j+i)).s=level (run step c j).s ∧
       pole (run step c (j+i)).s=pole (run step c j).s) := by
    induction i with
    | zero => exact .inr ⟨rfl,rfl⟩
    | succ i ih =>
      obtain ⟨e,h⟩ := g.rank (j:=j+i) (by omega) (by omega)
      rcases ih (by omega) with v|⟨v,u⟩
      · exact .inl (e.trans_lt v)
      rcases e.lt_or_eq with l|q
      · exact .inl (l.trans_eq v)
      exact .inr ⟨q.trans v,(h q).2.trans u⟩
  obtain ⟨i,h,u⟩ := changes g.w g.safe (t:=j) (by omega) (pole (run step c j).s)
  refine ⟨i,h,?_⟩
  obtain ⟨e,y⟩ := g.rank (j:=j+i) (by omega) (by omega)
  rcases r i h.le with v|⟨v,l⟩
  · exact e.trans_lt v
  rcases e.lt_or_eq with lt|q
  · exact lt.trans_eq v
  exact (u ((y q).1.trans l)).elim

theorem Gap.short (g : Gap x c n m t a) (lo : t≤j) (l : level (run step c j).s≤k) :
    n<j+(k+1)*m+limitM m+m := by
  induction k generalizing j with
  | zero =>
    by_contra! b
    obtain ⟨i,_,u⟩ := g.decrease lo (by simpa using b)
    omega
  | succ k ih =>
    rw [Nat.add_mul,one_mul]
    by_contra! b
    obtain ⟨i,h,u⟩ := g.decrease lo (by omega)
    have v := ih (j:=j+i+1) (by omega) (by omega)
    omega

end New18.Room.Time32
#print axioms New18.Room.Time32.Gap.short
