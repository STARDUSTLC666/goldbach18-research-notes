import SwitchReadout
/-! Exact minimum for the restricted local encoding problem.
All defined logical transitions must be preserved by a state map. -/
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace TM104.Switch
open ZeroStart S

def Preserves {σ : Type} (e : S → σ) (r : Rules σ) := ∀ s b w d t,
    prog s b=some (w,d,t) → r (e s) b=some (w,d,e t)
theorem realizes (m : Mode) : Preserves (number m) (rule m) :=
  fun s b w d t h => law m s b (w,d,t) h

def clash : ℕ → S → S → Bool
  | 0,_,_ => false
  | k+1,x,y =>
    let test := fun b => match prog x b,prog y b with
      | some (w,d,t),some (v,g,u) => decide (w≠v ∨ d≠g) || clash k t u
      | _,_ => false
    test false || test true

variable {σ : Type} {e : S → σ} {r : Rules σ}
theorem compatible (h : Preserves e r) (k : ℕ) (x y : S) (eq : e x=e y) :
    clash k x y=false := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih =>
    have leg (b : Bool) : (match prog x b,prog y b with
      | some (w,d,t),some (v,g,u) => decide (w≠v ∨ d≠g) || clash k t u
      | _,_ => false) = false := by
      cases a : prog x b with
      | none => rfl
      | some i =>
        rcases i with ⟨w,d,t⟩
        cases c : prog y b with
        | none => rfl
        | some i =>
          rcases i with ⟨v,g,u⟩
          have z := h _ _ _ _ _ a
          rw [eq,h _ _ _ _ _ c] at z
          obtain ⟨rfl,rfl,j⟩ : v=w ∧ g=d ∧ e u=e t := by simpa using z
          simp [ih t u j.symm]
    exact congrArg₂ Bool.or (leg false) (leg true)

def key (i : Fin 15) := name (m:=.small) i

theorem distinct : ∀ i j : Fin 15, i ≠ j → clash 2 (key i) (key j)=true := by
  decide +kernel

theorem mandatory (h : Preserves e r) : Function.Injective (fun i => e (key i)) := by
  intro i j eq
  by_contra ne
  have f := compatible h 2 _ _ eq
  rw [distinct i j ne] at f
  contradiction

theorem full (h : Preserves e r) (i : Fin 15) (b : Bool) : r (e (key i)) b ≠ none := by
  have k : ∀ j c, (prog (key j) c).isSome=true := by decide +kernel
  have z := k i b
  cases a : prog (key i) b with
  | none => simp [a] at z
  | some i =>
    rcases i with ⟨w,d,t⟩
    rw [h _ _ _ _ _ a]
    simp

theorem cardLower [Fintype σ] (h : Preserves e r) : 15 ≤ Fintype.card σ := by
  simpa using Fintype.card_le_of_injective _ (mandatory h)

theorem onto [Fintype σ] (h : Preserves e r) (tiny : Fintype.card σ ≤ 15) :
    Function.Surjective (fun i => e (key i)) := by
  apply ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨mandatory h,by rw [Fintype.card_fin];exact Nat.le_antisymm (cardLower h) tiny⟩).2

theorem lowerWithHole [Fintype σ] (h : Preserves e r) (s : σ) (b : Bool) (hole : r s b=none) :
    16 ≤ Fintype.card σ := by
  by_contra! low
  obtain ⟨i,rfl⟩ := onto h (by omega) s
  exact full h i b hole

theorem exits [Fintype σ] (h : Preserves e r) (tiny : Fintype.card σ ≤ 15)
    (s : S) (isExit : s=O ∨ s=X) : e s=e N ∨ e s=e B := by
  have k : ∀ i : Fin 15, clash 2 s (key i)=false → key i=N ∨ key i=B := by
    rcases isExit with rfl|rfl <;> decide +kernel
  obtain ⟨i,u⟩ := onto h tiny (e s)
  change e (key i)=e s at u
  rw [←u]
  rcases k i (compatible h 2 _ _ u.symm) with f|f <;> simp [f]

end TM104.Switch
#print axioms TM104.Switch.cardLower
#print axioms TM104.Switch.lowerWithHole
#print axioms TM104.Switch.exits
