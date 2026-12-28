import WheelStarts
/-! Complete classification of the 69 Q0 choices and 17 initial labels.
The predictor uses the finite certificate packets and the first four labels
that can represent a halting path. -/
set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4200000
namespace TM17.Recover.Stride
open Rows (HaltAt)
open Fold.Clock (unique)

def basic (q : Slot) (s : Fin 17) : Option ℕ :=
  match q with
  | none => some (if s=3 then 2 else if s=8 then 5 else if s=10 then 3 else 0)
  | some m => if code s m % 2=1 then some (code s m / 2) else none

def predict (q : Slot) (s : Fin 17) : Option ℕ :=
  if s=0 then (basic q 8).map Nat.pred
  else if s=14 then (basic q 3).map Nat.pred
  else if s=3 ∨ s=8 ∨ s=10 ∨ s=16 then basic q s
  else none

variable {s : Fin 17} {q : Slot}

def Correct (q : Slot) (s : Fin 17) (o : Option ℕ) :=
  ∀ t, HaltAt (table q) (blank s) t ↔ o=some t

theorem hit {t : ℕ} (h : HaltAt (table q) (blank s) t) : Correct q s (some t) := by
  intro i
  constructor
  · intro a
    have d := unique ((Label.halted _ _ _).mpr h) ((Label.halted _ _ _).mpr a)
    exact congrArg some d
  intro e
  rwa [←Option.some.inj e]

theorem missed (h : ∀ t, ¬HaltAt (table q) (blank s) t) : Correct q s none :=
  fun t => iff_of_false (h t) (by simp)

theorem plain (c : Core s) (q : Slot) : Correct q s (basic q s) := by
  cases q with
  | none =>
    rcases c with rfl|rfl|rfl|rfl
    · apply hit
      rw [←view_vacant]
      exact ⟨_,iterate_sound (y:=⟨16,[true,false],false,[]⟩) rfl,rfl⟩
    · apply hit
      rw [←view_vacant]
      exact ⟨_,iterate_sound (y:=⟨16,[true,false,true,true,false],false,[]⟩) rfl,rfl⟩
    · apply hit
      rw [←view_vacant]
      exact ⟨_,iterate_sound (y:=⟨16,[true,false,true],false,[]⟩) rfl,rfl⟩
    exact hit (t:=0) ⟨_,rfl,rfl⟩
  | some m =>
    have v := certificates c m
    unfold verify at v
    dsimp only at v
    simp only [basic]
    by_cases z : code s m=0
    · rw [ite_eq_left z] at v
      have w := Wheel.allGrow (s:=s) (m:=m) (of_decide_eq_true v)
      rw [z,ite_eq_right (by decide : ¬(0:ℕ)%2=1)]
      exact missed (Wheel.forever w)
    rw [ite_eq_right z] at v
    by_cases odd : code s m%2=1
    · rw [ite_eq_left odd] at v ⊢
      unfold brief at v
      cases a : iterate (table (some m)) (vacant s) (code s m/2) with
      | none => rw [a] at v; contradiction
      | some x =>
        rw [a] at v
        have d : code s m/2 <4094 ∧ act (table (some m)) x.s x.here=none :=
          of_decide_eq_true v
        apply hit
        exact ⟨view x,by rw [←view_vacant];exact iterate_sound a,Option.map_eq_none_iff.mpr d.2⟩
    rw [ite_eq_right odd] at v ⊢
    exact missed (infinite v)

theorem delayed {d : Fin 17} {o : Option ℕ}
    (link : step (table q) (blank d)=some (blank s)) (right : Correct q d o) :
    Correct q s (o.map Nat.pred) := by
  have later (t : ℕ) :
      HaltAt (table q) (blank d) (t+1) ↔ HaltAt (table q) (blank s) t := by
    have a : run (table q) (blank d) (t+1)=run (table q) (blank s) t := by
      rw [Nat.add_comm t,run_add]
      change (step (table q) (blank d)).bind _=_
      rw [link];rfl
    unfold HaltAt
    rw [a]
  intro t
  rw [←later,right]
  constructor
  · intro f
    rw [f];rfl
  intro h
  obtain ⟨k,e,rfl⟩ := Option.map_eq_some_iff.mp h
  cases k with
  | zero =>
    obtain ⟨x,g,b⟩ := (right 0).mpr e
    obtain rfl := Option.some.inj g
    rw [link] at b
    contradiction
  | succ k => exact e

theorem correct (q : Slot) (s : Fin 17) : Correct q s (predict q s) := by
  rcases fourOrDrift q s with c|rfl|rfl|⟨x,f,h⟩
  · have eq : predict q s=basic q s := by
      rcases c with rfl|rfl|rfl|rfl <;> rfl
    rw [eq];exact plain c q
  · exact delayed (s:=0) (d:=8) (q:=q) (by simp [step,table,blank]) (plain (.inr (.inl rfl)) q)
  · exact delayed (s:=14) (d:=3) (q:=q) (by simp [step,table,blank]) (plain (.inl rfl) q)
  by_cases c : Core s
  · have eq : predict q s=basic q s := by
      rcases c with rfl|rfl|rfl|rfl <;> rfl
    rw [eq];exact plain c q
  by_cases a : s=0
  · subst s;exact delayed (s:=0) (d:=8) (q:=q) (by simp [step,table,blank]) (plain (.inr (.inl rfl)) q)
  by_cases b : s=14
  · subst s;exact delayed (s:=14) (d:=3) (q:=q) (by simp [step,table,blank]) (plain (.inl rfl) q)
  unfold predict
  unfold Core at c
  rw [ite_eq_right a,ite_eq_right b,ite_eq_right c]
  exact missed (live q f h)

end TM17.Recover.Stride
#print axioms TM17.Recover.Stride.correct
