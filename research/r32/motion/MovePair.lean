import ThreeMoves
/-! A read and direction see the F phase. A write and direction see
the M phase. Both detectors use only two successive updates. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace New18.Motion

def rise (x : FullConf) :=
  x.2 0=false ∧ dir x=false ∧ (fullStep x).2 0=true ∧ dir (fullStep x)=true

def drop (x : FullConf) :=
  (code x).1=true ∧ dir x=true ∧ (code (fullStep x)).1=false ∧ dir (fullStep x)=false

def localPair (s : State) (h b : Bool) : Prop :=
  let v := action s h
  let w := action v.2.2 b
  (h=false ∧ v.2.1=false ∧ b=true ∧ w.2.1=true → s=.F ∧ h=false ∧ b=true) ∧
  (v.1=true ∧ v.2.1=true ∧ w.1=false ∧ w.2.1=false → s=.M ∧ h=true ∧ b=false)

instance (s : State) (h b : Bool) : Decidable (localPair s h b) := by
  unfold localPair
  dsimp only
  infer_instance

theorem pair_cases (s : State) : ∀ h b, localPair s h b := by cases s <;> decide +kernel

theorem two_updates (x : FullConf) : swings x ↔ rise x ∨ drop x := by
  constructor
  · intro a
    rcases classify x a with ⟨s,h,b⟩|⟨s,h,b⟩
    · right
      have g : code x = (true,true,.F) := by rw [code,s,h];rfl
      have v : code (fullStep x) = (false,false,.M) := by
        change action (code x).2.2 ((fullStep x).2 0) = _
        rw [g,b];rfl
      simp only [drop,dir,g,v,and_self]
    left
    exact ⟨h,by rw [dir,code,s,h];rfl,b,by
      change (action (action x.1 (x.2 0)).2.2 ((fullStep x).2 0)).2.1=true
      rw [s,h,b];rfl⟩
  intro a
  have l := pair_cases x.1 (x.2 0) ((fullStep x).2 0)
  have k : dir x ≠ dir (fullStep x) := by
    rcases a with ⟨_,r,_,t⟩|⟨_,r,_,t⟩ <;> rw [r,t] <;> decide
  have h : code (fullStep (fullStep x)) =
      action (code (fullStep x)).2.2 (code x).1 := by
    change action (code (fullStep x)).2.2 ((fullStep (fullStep x)).2 0) = _
    rw [return_cell _ k]
  have y : dir (fullStep x) ≠ dir (fullStep (fullStep x)) := by
    unfold dir
    rw [h]
    change (action (code x).2.2 ((fullStep x).2 0)).2.1 ≠
      (action (action (code x).2.2 ((fullStep x).2 0)).2.2 (code x).1).2.1
    rcases a with a|a
    · obtain ⟨e,t,b⟩ := l.1 a
      rw [code,e,t,b];decide
    obtain ⟨e,t,b⟩ := l.2 a
    rw [code,e,t,b];decide
  refine ⟨k,y,?_⟩
  unfold dir
  have z : code (fullStep (fullStep (fullStep x))) =
      action (code (fullStep (fullStep x))).2.2 (code (fullStep x)).1 := by
    change action (code (fullStep (fullStep x))).2.2 ((fullStep (fullStep (fullStep x))).2 0) = _
    rw [return_cell _ y]
  rw [z,h,show code (fullStep x) = action (code x).2.2 ((fullStep x).2 0) from rfl]
  rcases a with a|a
  · obtain ⟨e,t,b⟩ := l.1 a
    rw [code,e,t,b];decide
  obtain ⟨e,t,b⟩ := l.2 a
  rw [code,e,t,b];decide

def reading (t : ℕ) := rise (run fullStep fullBlank t)
def writing (t : ℕ) := drop (run fullStep fullBlank t)

theorem pair_iff (t : ℕ) : alarm t ↔ reading t ∨ writing t :=
  two_updates (run fullStep fullBlank t)

theorem sparse_pair (s : ℕ → ℕ) (u : ∀ b, ∃ i, b<s i) :
    FullNoRepeat ↔ ∀ i, ¬reading (s i) ∧ ¬writing (s i) := by
  rw [sampled s u]
  simp only [pair_iff,not_or]
end New18.Motion
#print axioms New18.Motion.two_updates
#print axioms New18.Motion.sparse_pair
