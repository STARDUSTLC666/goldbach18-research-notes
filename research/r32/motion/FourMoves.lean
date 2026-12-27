import TickFinal
/-! Four successive head directions detect the exact onset of recurrence.
The forward direction holds on every two-sided tape. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace New18.Motion
def code (x : FullConf) := action x.1 (x.2 0)
def dir (x : FullConf) := (code x).2.1
def alt (a b c d : Bool) : Prop := a≠b ∧ b≠c ∧ c≠d
instance (a b c d : Bool) : Decidable (alt a b c d) := by unfold alt; infer_instance

def swings (x : FullConf) : Prop :=
  alt (dir x) (dir (fullStep x)) (dir (fullStep (fullStep x)))
    (dir (fullStep (fullStep (fullStep x))))

def localLaw (s : State) (h b : Bool) : Prop :=
  let v := action s h
  let w := action v.2.2 b
  let y := action w.2.2 v.1
  let z := action y.2.2 w.1
  alt v.2.1 w.2.1 y.2.1 z.2.1 →
    (s=.M ∧ h=true ∧ b=false) ∨ (s=.F ∧ h=false ∧ b=true)
instance (s : State) (h b : Bool) : Decidable (localLaw s h b) := by
  unfold localLaw
  dsimp only
  infer_instance

theorem enumerate (s : State) : ∀ h b, localLaw s h b := by
  cases s <;> decide +kernel

lemma return_cell (x : FullConf) (h : dir x ≠ dir (fullStep x)) :
    (fullStep (fullStep x)).2 0 = (code x).1 := by
  change (let j := (0:ℤ)+(if dir (fullStep x) then 1 else -1)
          if j=0 then (code (fullStep x)).1 else
            (let k := j+(if dir x then 1 else -1)
             if k=0 then (code x).1 else x.2 k)) = _
  rcases Bool.eq_false_or_eq_true (dir x) with a|a <;>
    rcases Bool.eq_false_or_eq_true (dir (fullStep x)) with b|b <;>
    simp [a,b] at h ⊢

lemma classify (x : FullConf) (u : swings x) :
    (x.1=.M ∧ x.2 0=true ∧ (fullStep x).2 0=false) ∨
    (x.1=.F ∧ x.2 0=false ∧ (fullStep x).2 0=true) := by
  apply enumerate x.1 (x.2 0) ((fullStep x).2 0)
  have a := return_cell x u.1
  have b := return_cell (fullStep x) u.2.1
  have y : code (fullStep (fullStep x)) =
      action (code (fullStep x)).2.2 (code x).1 := by
    change action (code (fullStep x)).2.2 ((fullStep (fullStep x)).2 0) = _
    rw [a]
  have z : code (fullStep (fullStep (fullStep x))) =
      action (code (fullStep (fullStep x))).2.2 (code (fullStep x)).1 := by
    change action (code (fullStep (fullStep x))).2.2 ((fullStep (fullStep (fullStep x))).2 0) = _
    rw [b]
  unfold swings dir at u
  rw [z,y] at u
  exact u

theorem frozen (x : FullConf) (u : swings x) : fullStep (fullStep x)=x := by
  obtain ⟨s,t⟩ := x
  rcases classify (s,t) u with ⟨e,l,r⟩|⟨e,l,r⟩
  · change s=.M at e
    subst s
    change t 0=true at l
    have v : t 1=false := by simpa [fullStep,l,action] using r
    apply Prod.ext
    · simp [fullStep,l,v,action]
    funext i
    simp [fullStep,l,v,action]
    by_cases a : i=1
    · subst i; simp [v]
    by_cases b : i=0
    · subst i; simp [l]
    simp [b,show i + -1 ≠ 0 by omega]
  change s=.F at e
  subst s
  change t 0=false at l
  have v : t (-1)=true := by simpa [fullStep,l,action] using r
  apply Prod.ext
  · simp [fullStep,l,v,action]
  funext i
  simp [fullStep,l,v,action]
  by_cases a : i= -1
  · subst i; simp [v]
  by_cases b : i=0
  · subst i; simp [l]
  simp [b,show i + 1 ≠ 0 by omega]
end New18.Motion
#print axioms New18.Motion.enumerate
#print axioms New18.Motion.frozen
