import SixWindows
/-! Six distinct indices of disagreement. The recorded symbols are writes
and directions only. A missing move is recorded as none from then on. -/
set_option autoImplicit false
set_option maxHeartbeats 9000000
namespace Windows
open ZeroStart
variable {σ : Type}

def event (m : Rules σ) (x : Zipper σ) (t : ℕ) : Option (Bool × Bool) :=
  (iter (tick m) x t).bind fun y =>
    (m y.state (front y.fore)).map fun a => (a.1,a.2.1)

theorem nextEvent (m : Rules σ) (x : Zipper σ) (t : ℕ) :
    event m x (t+1) = (tick m x).bind (fun y => event m y t) := by
  unfold event
  rw [Nat.add_comm,iter_add,show iter (tick m) x 1=tick m x by rfl]
  cases tick m x <;> rfl

theorem spec (z : Sample) (m : Rules σ) (x : Zipper σ) (i k : ℕ) :
    checkWord z m x i k = true ↔
      ∀ j, j < k → event m x j = some (writeBit z (i+j),direction z (i+j)) := by
  induction k generalizing i x with
  | zero => simp [checkWord]
  | succ k ih =>
    rw [checkWord]
    have first : event m x 0 =
        (m x.state (front x.fore)).map (fun a => (a.1,a.2.1)) := rfl
    cases e : m x.state (front x.fore) with
    | none =>
      constructor
      · intro h; contradiction
      intro h
      have b := h 0 (by omega)
      simp [first,e] at b
    | some a =>
      obtain ⟨w,d,u⟩ := a
      simp only [Bool.and_eq_true,beq_iff_eq,ih]
      constructor
      · rintro ⟨⟨gw,gd⟩,g⟩ j hj
        cases j with
        | zero => simp [first,e,gw,gd]
        | succ j =>
          rw [nextEvent,tick,e,show i+j.succ=i+1+j by omega]
          exact g j (by omega)
      intro h
      refine ⟨?_,?_⟩
      · simpa [first,e] using h 0 (by omega)
      intro j hj
      have a := h (j+1) (by omega)
      rw [nextEvent,tick,e,show i+(j+1)=i+1+j by omega] at a
      exact a

def reference := event TM100.Flip.prog (seed TM100.Flip.S.H)

def Differs (m : Machine 16) (x : Zipper (Fin 16)) (u v : ℕ) :=
  ∃ i, u ≤ i ∧ i < v ∧ event m x i ≠ reference i

theorem gap {z : Sample} {u : ℕ} (a : Exact z u)
    (m : Machine 16) (x : Zipper (Fin 16)) : Differs m x u (u+z.size) := by
  obtain ⟨⟨y,r,p⟩,_,no⟩ := a
  rw [Emits,checkWord_eq,spec] at p
  by_contra bad
  have sameEvents : ∀ j, j<z.size →
      event m x (u+j) = some (writeBit z (16+j),direction z (16+j)) := by
    intro j hj
    have eq : event m x (u+j)=reference (u+j) :=
      Classical.byContradiction fun ne => bad ⟨_,by omega,by omega,ne⟩
    rw [eq,reference,event,iter_add,r]
    exact p j hj
  cases e : iter (tick m) x u with
  | none =>
    have b := sameEvents 0 (by
      by_contra! h
      have zero : z.size=0 := by omega
      have t : Emits z m x.state (cells x.back x.fore) := by rw [Emits,zero];rfl
      have := no m x.state _ t
      omega)
    rw [event,iter_add,e] at b
    contradiction
  | some w =>
    have t : Emits z m w.state (cells w.back w.fore) := by
      rw [Emits,checkWord_eq,spec]
      intro j hj
      have h := sameEvents j hj
      rw [event,iter_add,e] at h
      exact h
    have := no m w.state _ t
    omega

theorem six (m : Machine 16) (x : Zipper (Fin 16)) :
    Differs m x 117 384 ∧ Differs m x 392 563 ∧ Differs m x 907 1065 ∧
    Differs m x 1983 2227 ∧ Differs m x 4115 4485 ∧ Differs m x 7737 8285 :=
  ⟨gap sharp0 m x,gap sharp1 m x,gap sharp2 m x,gap sharp3 m x,
    gap sharp4 m x,gap sharp5 m x⟩
end Windows
#print axioms Windows.six
