import GateCut
/-! The obstruction can be certified using only two *finite* test inputs.
Each port may have its own block sizes and its own time budget. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace TM17.Gate

def blocks (a b : ℕ) : Word := fun i =>
  decide (-(a : ℤ) ≤ i ∧ i ≠ 0 ∧ i ≤ (b : ℤ))

def finiteTest (m : M) : Prop :=
  ∀ s, port s → ∃ (a b n : ℕ) (x : Config 17), n ≤ a ∧ n ≤ b ∧
    run m (s,blocks a b) (n+1) = some x ∧ x.1 = 15

def agree (n : ℕ) (u v : Word) : Prop :=
  ∀ i : ℤ, -(n : ℤ) ≤ i → i ≤ (n : ℤ) → u i = v i

theorem moveAgreement {n : ℕ} {u v : Word} (a : agree (n+1) u v)
    (w d : Bool) : agree n (move u w d) (move v w d) := by
  intro i hi hj
  unfold move
  cases d <;> dsimp <;> rw [a _ (by omega) (by omega)]

theorem sameState (m : M) (n : ℕ) (s : State) {u v : Word} (a : agree n u v) :
    (run m (s,u) (n+1)).map Prod.fst = (run m (s,v) (n+1)).map Prod.fst := by
  induction n generalizing s u v with
  | zero =>
    rw [headStep,headStep]
    simp only [step,run, a 0 (by decide) (by decide)]
    cases (if v 0 then (m s).2 else (m s).1) with
    | none => rfl
    | some op => rcases op with ⟨w,d,t⟩; rfl
  | succ n ih =>
    rw [headStep,headStep]
    have eq : v 0 = u 0 := (a 0 (by omega) (by omega)).symm
    cases h : act m s (u 0) with
    | none =>
      have e (r : Word) (er : r 0 = u 0) : step m (s,r) = none := by
        change (act m s (r 0)).map _ = _
        rw [er,h];rfl
      rw [e u rfl,e v eq]
    | some op =>
      rcases op with ⟨w,d,t⟩
      have g : act m s (v 0) = some (w,d,t) := eq.symm ▸ h
      rw [one h,one g,Option.bind_some,Option.bind_some]
      exact ih t (moveAgreement a w d)

theorem fromFinite {m : M} (h : finiteTest m) : ready m := by
  intro s p
  obtain ⟨a,b,n,x,ha,hb,r,e⟩ := h s p
  have loc : agree n (blocks a b) gap := by
    intro i il ir
    simp [blocks,gap,show -(a : ℤ) ≤ i by omega,show i ≤ (b : ℤ) by omega]
  have eq := sameState m n s loc
  rw [r,Option.map_some,e] at eq
  obtain ⟨y,hy,ey⟩ := Option.map_eq_some_iff.mp eq.symm
  exact ⟨n,y,hy,ey⟩

theorem finiteCut {m : M} (a : Skeleton m) (b : finiteTest m) (c : sweep m) :
    shape m ∧ ∀ s w, six s w → act m s w ≠ none :=
  ⟨forced a (fromFinite b) c,required a (fromFinite b) c⟩

#print axioms finiteCut
end TM17.Gate
