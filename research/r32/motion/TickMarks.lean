import TickWindow
/-! A mark guarantees a left-hand zero within two transitions.
A cover allows an unmarked final endpoint to facilitate concatenation. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 10000
namespace New18.Tick
variable {x y : Conf} {m t u v b c : ℕ}

def Mark (x : Conf) : Prop := ∃ j, j ≤ 2 ∧ cell (run step x j) (-1)=false
def Near (x : Conf) (t b : ℕ) : Prop :=
  ∀ i, i<t → ∃ j, i≤j ∧ j≤i+b ∧ (j=t ∨ Mark (run step x j))

theorem shallow (le : t ≤ b) (x : Conf) : Near x t b :=
  fun i h => ⟨t,h.le,by omega,.inl rfl⟩

theorem Near.more (a : Near x t b) (h : b≤c) : Near x t c := by
  intro i l
  obtain ⟨j,r,p,g⟩ := a i l
  exact ⟨j,r,by omega,g⟩

theorem Near.pad (a : Near x t b) (h : b+u≤c) : Near x (t+u) c := by
  intro i l
  by_cases m : t≤i+c
  · by_cases g : t+u≤i+c
    · exact ⟨t+u,l.le,g,.inl rfl⟩
    have z : i<t := by omega
    obtain ⟨j,r,p,o|o⟩ := a i z
    · omega
    exact ⟨j,r,by omega,.inr o⟩
  obtain ⟨j,r,p,o|o⟩ := a i (by omega)
  · omega
  exact ⟨j,r,by omega,.inr o⟩

theorem Near.thenAt (a : Near x t b) (h : At x y t) (m : Mark y)
    (z : Near y u b) : Near x (t+u) b := by
  unfold At at h
  intro i l
  by_cases r : i<t
  · obtain ⟨j,v,w,f⟩ := a i r
    refine ⟨j,v,w,.inr ?_⟩
    rcases f with rfl|f
    · rwa [h]
    exact f
  obtain ⟨j,v,w,f⟩ := z (i-t) (by omega)
  refine ⟨t+j,by omega,by omega,?_⟩
  rw [run_add,h]
  exact f.imp (fun x => by omega) id

theorem enterMark (l r : Tape) (n : ℕ) : Mark (entry l r n) := by
  refine ⟨0,by decide,?_⟩
  change halfRead (push false (norm l)) 0 = false
  cases norm l <;> rfl

theorem trialMark (l r : Tape) (t d : ℕ) (h : 0<d) : Mark (trial l r t d) := by
  cases d with
  | zero => omega
  | succ d =>
    refine ⟨0,by decide,?_⟩
    change halfRead (push false (norm (z d ++ w (t+2) ++ false::l))) 0 = false
    cases norm (z d ++ w (t+2) ++ false::l) <;> rfl

theorem innerMark (l r : Tape) (u s a b : ℕ) (h : 1≤s) :
    Mark (inner l r u s a b) := by
  cases u with
  | zero =>
    refine ⟨1,by decide,?_⟩
    change halfRead (push false (norm l)) 0 = false
    cases norm l <;> rfl
  | succ u =>
    obtain ⟨s,rfl⟩ : ∃ j, s=j+1 := ⟨s-1,by omega⟩
    refine ⟨2,by decide,?_⟩
    unfold inner
    simp only [List.append_assoc]
    rw [ws,List.cons_append,flipL,zs,List.cons_append]
    rw [show 2=1+1 by rfl,run,run,run,
      rstep (show action .I true = (true,true,.L) from rfl),
      rstep (show action .L false = (false,true,.L) from rfl)]
    rfl

theorem inside_near (l r : Tape) (u s a b n : ℕ) (h : 1≤s) (f : u+s+a+b≤n) :
    Near (inner l r u s a b) (inside u s a b) (2*n+7) := by
  induction u generalizing s a b with
  | zero => exact shallow (by rw [inside];omega) _
  | succ u ih =>
    cases b with
    | zero =>
      have e : At (inner l r (u+1) s a 0) (inner l r u (s+1) 0 a) (2*s+2*a+9) := by
        unfold At
        convert ((wrapTrace l r u s a).erase (by intro x;cases x)).1 using 2
        omega
      rw [inside]
      exact (shallow (by omega) _).thenAt e (innerMark _ _ _ _ _ _ (by omega))
        (ih _ _ _ (by omega) (by omega))
    | succ b =>
      have e : At (inner l r (u+1) s a (b+1)) (inner l r u (s+1) (a+1) b) (2*s+2*b+7) := by
        unfold At
        convert ((advance l r u s a b).erase (by intro x;cases x)).1 using 2
        omega
      rw [inside]
      exact (shallow (by omega) _).thenAt e (innerMark _ _ _ _ _ _ (by omega))
        (ih _ _ _ (by omega) (by omega))
end New18.Tick
#print axioms New18.Tick.inside_near
