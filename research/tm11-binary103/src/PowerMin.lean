import PowerTime
/-! Exact minimum for the halt predicate alone. The competitor can choose
the six colors, the state labels, the running times and all outputs. -/
set_option autoImplicit false
namespace TM103.Half
open ZeroStart TM16.Nine TM16.Port
variable {σ : Type} {P : Rules σ} {q : Labels σ} {c : Code}

theorem equalHalt (P : Rules σ) (z : Zipper σ) (t : ℕ) :
    Stops (step P) (view z) t ↔ Stops (tick P) z t := by
  constructor
  · rintro ⟨_,g,b⟩
    rw [carry] at g
    cases e : iter (tick P) z t with
    | none => simp [e] at g
    | some y =>
      rw [e,Option.map_some] at g
      rw [←Option.some.inj g,one] at b
      exact ⟨y,e,by simpa using b⟩
  · rintro ⟨y,g,b⟩
    exact ⟨view y,by rw [carry,g];rfl,by rw [one,b];rfl⟩

def Recognizes (P : Rules σ) (q : Labels σ) (c : Code) : Prop :=
  Bare P q c ∧ ∀ n : ℕ,
    (∃ t, Stops (step P) (view (probe q c (n+2) [] [])) t) ↔ ∃ k : ℕ, n+1=2^k

theorem recognizes : Recognizes power mark tint := by
  refine ⟨base,fun n => ⟨?_,?_⟩⟩
  · rintro ⟨t,h⟩
    exact rejection n t [] h
  · rintro ⟨k,e⟩
    exact ⟨_,acceptance k n e []⟩

theorem notThree (k : ℕ) : 3 ≠ (2:ℕ)^k := by
  cases k with
  | zero => decide
  | succ k => rw [pow_succ];omega

theorem notSix (k : ℕ) : 6 ≠ (2:ℕ)^k := by
  cases k with
  | zero => decide
  | succ k => rw [pow_succ];have := notThree k;omega

theorem rankPower [Fintype σ] (h : Recognizes P q c) : 11 ≤ Fintype.card σ := by
  obtain ⟨t,v⟩ := (h.2 0).mpr ⟨0,rfl⟩
  refine escapeRank h.1 2 3 (by decide) (by decide) [] [] [] [] ?_ ?_ 2 t [] []
    ((equalHalt _ _ _).mp v)
  · intro a
    obtain ⟨k,e⟩ := (h.2 2).mp ⟨_,(equalHalt _ _ _).mpr a⟩
    exact notThree k e
  · intro a
    obtain ⟨k,e⟩ := (h.2 5).mp ⟨_,(equalHalt _ _ _).mpr a⟩
    exact notSix k e

theorem leastPower : IsLeast {k : ℕ | ∃ (P : Rules (Fin k)) (q : Labels (Fin k))
    (c : Code), Recognizes P q c} 11 := by
  refine ⟨⟨power,mark,tint,recognizes⟩,?_⟩
  rintro k ⟨P,q,c,h⟩
  simpa using rankPower h

theorem twoCycle (n : ℕ) (r : Bits) (h : ¬ ∃ k : ℕ, n+1=2^k) :
    ∃ t y, iter (step power) (sample n r) t = some y ∧ iter (step power) y 2 = some y := by
  induction n using Nat.strong_induction_on generalizing r with
  | ind n ih =>
    have e : n ≠ 0 := fun z => h ⟨0,by rw [z];rfl⟩
    by_cases d : n%2=1
    · obtain ⟨j,rfl⟩ : ∃ j, n=2*j+1 := ⟨n/2,by omega⟩
      have a : ¬ ∃ k : ℕ, j+1=2^k := by
        rintro ⟨k,v⟩
        exact h ⟨k+1,by rw [pow_succ,←v];omega⟩
      obtain ⟨_,_,g,b⟩ := ih j (by omega) (frame true j r) a
      exact ⟨_,_,followed (halfLen j r) g,b⟩
    · obtain ⟨j,rfl⟩ : ∃ j, n=2*(j+1) := ⟨n/2-1,by omega⟩
      exact ⟨_,trap j r⟩

end TM103.Half
#print axioms TM103.Half.leastPower
#print axioms TM103.Half.twoCycle
