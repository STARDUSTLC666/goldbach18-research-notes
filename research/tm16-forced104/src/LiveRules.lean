import MotionExclude
/-! Variant that only demands a defined final instruction.
There is no condition on its write, direction or successor. -/
set_option autoImplicit false
namespace Cut104
variable {z : Sample} {m : Machine 16} {q : Q}

def Live (z : Sample) (m : Machine 16) (q : Q) :=
  (m (q (16+z.size)) (readBit z (16+z.size))).isSome=true

theorem addActive (p : Counter) (last : Live p.z p.m p.q) (j i : ℕ)
    (a : decide (16 ≤ i ∧ i ≤ 16+p.z.size ∧ known p.z i=true ∧ readBit p.z i=(j%2 == 1))=true)
    (h : Filled p j) (e : p.q i=p.q (j/2)) : Filled p (j+1) := by
  intro k lk
  by_cases l : k=j
  · subst k
    obtain ⟨lo,hi,knownHere,b⟩ := of_decide_eq_true a
    rw [←e,←b]
    rcases hi.eq_or_lt with eq|lt
    · rw [eq];exact last
    · rw [p.steps i lo lt knownHere];rfl
  · exact h k (by omega)

def NoLive (z : Sample) : Prop :=
  ∀ (m : Machine 16) (q : Q), Consistent z m q → Live z m q →
    (∀ i j, i<16 → j<16 → q i=q j → i=j) →
    (∀ s, ∃ j, j<16 ∧ s=q j) →
    (∃ s b, m s b=none) →
    (∀ i, i<14 → q (16+anchors z i)=q i) → False

theorem excludeLive (cluster : Cluster z) (deny : NoLive z) (hole : ∃ a b, m a b=none) (h : Consistent z m q) (ok : Live z m q) : False := by
  obtain ⟨u,bij,lab⟩ := extend cluster h
  have co : Consistent z m (put u q) := by
    intro i lo hi
    simp only [put, dite_eq_right (by omega : ¬i<16),dite_eq_right (by omega : ¬i+1<16)]
    exact h _ lo hi
  have inj : ∀ i j, i<16 → j<16 → put u q i=put u q j → i=j := by
    intro i j a b e
    simp only [put,dite_eq_left a,dite_eq_left b] at e
    have eq : (⟨i,a⟩ : Fin 16)=⟨j,b⟩ := bij.1 e
    exact congrArg Fin.val eq
  have surj : ∀ s, ∃ j, j<16 ∧ s=put u q j := by
    intro s
    obtain ⟨j,rfl⟩ := bij.2 s
    exact ⟨j.val,j.isLt,by simp [put]⟩
  apply deny m _ co _ inj surj hole
  swap
  · unfold Live
    rw [put, dite_eq_right (by omega : ¬16+z.size<16)]
    exact ok
  intro i lo
  simp only [put,dite_eq_right (by omega : ¬16+anchors z i<16),dite_eq_left (by omega : i<16)]
  exact (lab ⟨i,lo⟩).symm
end Cut104
