import TurnSensor
import Mathlib.Algebra.Group.Nat.Even
/-! Exhaustive blank-tape halting classification of the Sensor family.
No restriction on the starting label. Adapted in part from PhaseBlank. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace TM17.Turn.Branch.Sensor

def drift (x : Tape 17) : Prop :=
  x.here=false ∧ ((x.right=[] ∧ (x.s=0 ∨ x.s=5 ∨ x.s=11 ∨ x.s=13)) ∨
    (x.left=[] ∧ (x.s=6 ∨ x.s=7 ∨ x.s=14)))
instance (x : Tape 17) : Decidable (drift x) := by unfold drift;infer_instance


def atSix (s : Fin 17) :=
  (iterate (sensor none) (vacant s) 6).getD (vacant s)

theorem ordinary : ∀ s : Fin 17, s≠2 → s≠4 →
    iterate (sensor none) (vacant s) 6=some (atSix s) ∧ drift (atSix s) := by
  decide +kernel

theorem stepDrift {x : Tape 17} (h : drift x) :
    ∃ y, Go (sensor none) 1 x y ∧ drift y := by
  rcases x with ⟨s,l,b,r⟩
  simp only [drift] at h
  rcases h with ⟨rfl,⟨rfl,h⟩|⟨rfl,h⟩⟩
  · rcases h with rfl|rfl|rfl|rfl
    · exact ⟨R 0 (true::l) [],rfl,rfl,.inl ⟨rfl,.inl rfl⟩⟩
    · exact ⟨R 5 (false::l) [],rfl,rfl,.inl ⟨rfl,.inr (.inl rfl)⟩⟩
    · exact ⟨R 11 (false::l) [],rfl,rfl,.inl ⟨rfl,.inr (.inr (.inl rfl))⟩⟩
    · exact ⟨R 13 (false::l) [],rfl,rfl,.inl ⟨rfl,.inr (.inr (.inr rfl))⟩⟩
  rcases h with rfl|rfl|rfl
  · exact ⟨L 6 [] (false::r),rfl,rfl,.inr ⟨rfl,.inl rfl⟩⟩
  · exact ⟨L 7 [] (false::r),rfl,rfl,.inr ⟨rfl,.inr (.inl rfl)⟩⟩
  exact ⟨L 14 [] (true::r),rfl,rfl,.inr ⟨rfl,.inr (.inr rfl)⟩⟩


theorem onward {s : Fin 17} (a : s≠2) (b : s≠4) (i : ℕ) :
    ∃ z, Go (sensor none) (6+i) (vacant s) z ∧ drift z := by
  induction i with
  | zero => exact ⟨_,ordinary s a b⟩
  | succ i ih =>
    obtain ⟨z,r,h⟩ := ih
    obtain ⟨w,g,d⟩ := stepDrift h
    exact ⟨w,r.plus g,d⟩

def haltsAt (e : Hole) (s : Fin 17) (t : ℕ) :=
  ∃ z, run (sensor e) (blank s) t=some z ∧ step (sensor e) z=none

theorem definedAct (u : Move 17) : ∀ s b, (act (sensor (some u)) s b).isSome=true := by
  have h : ∀ x d j s b, (act (sensor (some (x,d,j))) s b).isSome=true := by decide +kernel
  exact h u.1 u.2.1 u.2.2

theorem noStop (u : Move 17) (z : Config 17) : step (sensor (some u)) z ≠ none := by
  have h := definedAct u z.1 (z.2 0)
  unfold step act at *
  cases h' : if z.2 0 then (sensor (some u) z.1).2 else (sensor (some u) z.1).1 with
  | none => rw [h'] at h; contradiction
  | some _ => simp [h']

theorem once {e : Hole} {s : Fin 17} {i t : ℕ} (halt : haltsAt e s i)
    (lt : i<t) : run (sensor e) (blank s) t=none := by
  obtain ⟨z,g,d⟩ := halt
  rw [show t=i+1+(t-(i+1)) by omega,run_add,run_add _ _ i,g,Option.bind_some]
  change (step (sensor e) z).bind _=_
  rw [d];rfl

theorem oneTime {e : Hole} {s : Fin 17} {i t : ℕ}
    (h : haltsAt e s i) (g : haltsAt e s t) : i=t := by
  rcases lt_trichotomy i t with lt|eq|gt
  · obtain ⟨z,r,_⟩ := g
    rw [once h lt] at r;contradiction
  · exact eq
  · obtain ⟨z,r,_⟩ := h
    rw [once g gt] at r;contradiction

theorem now : haltsAt none 4 0 := ⟨blank 4,rfl,rfl⟩
theorem later : haltsAt none 2 1 :=
  ⟨view (R 4 [true] []), by
    rw [←view_vacant]
    exact iterate_sound (show Go (sensor none) 1 (vacant 2) (R 4 [true] []) from rfl),rfl⟩

theorem exactly (e : Hole) (s : Fin 17) (t : ℕ) :
    haltsAt e s t ↔ e=none ∧ ((s=4 ∧ t=0) ∨ (s=2 ∧ t=1)) := by
  constructor
  · intro h
    cases e with
    | some u =>
      obtain ⟨z,_,d⟩ := h
      exact (noStop u z d).elim
    | none =>
      by_cases a : s=2
      · subst s;exact ⟨rfl,.inr ⟨rfl,oneTime h later⟩⟩
      by_cases b : s=4
      · subst s;exact ⟨rfl,.inl ⟨rfl,oneTime h now⟩⟩
      obtain ⟨z,g,_⟩ := onward a b t
      have d := once h (show t<6+t by omega)
      rw [←view_vacant,iterate_sound g] at d
      contradiction
  rintro ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact now
  · exact later

def bad (n : ℕ) := 4 ≤ n ∧ Even n ∧
  ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p + q ≠ n

def spec (e : Hole) (s : Fin 17) :=
  ((∃ t, haltsAt e s t) ↔ ∃ n, bad n) ∧
  (∀ t, haltsAt e s t → ∃ n, bad n ∧ n≤2*t+4)

theorem small {n : ℕ} (hi : n≤6) : ¬bad n := by
  rintro ⟨lo,⟨k,h⟩,no⟩
  rcases show n=4 ∨ n=6 by omega with rfl|rfl
  · exact no 2 2 (by decide) (by decide) rfl
  · exact no 3 3 (by decide) (by decide) rfl

theorem reduction (e : Hole) (s : Fin 17) :
    spec e s ↔ (e=none → s≠4 ∧ s≠2) ∧ (∀ n, ¬bad n) := by
  constructor
  · intro ok
    have no (t : ℕ) (h : haltsAt e s t) : False := by
      obtain ⟨n,b,le⟩ := ok.2 t h
      have bound := ((exactly e s t).mp h).2
      exact small (by omega) b
    refine ⟨?_,?_⟩
    · rintro rfl
      exact ⟨fun h => no 0 (h.symm ▸ now),fun h => no 1 (h.symm ▸ later)⟩
    · intro n b
      obtain ⟨t,ht⟩ := ok.1.mpr ⟨n,b⟩
      exact no t ht
  rintro ⟨cond,h⟩
  have no (t : ℕ) (g : haltsAt e s t) : False := by
    obtain ⟨u,v⟩ := (exactly e s t).mp g
    rcases v with a|a
    · exact (cond u).1 a.1
    · exact (cond u).2 a.1
  exact ⟨⟨fun ⟨t,g⟩ => (no t g).elim,fun ⟨n,b⟩ => (h n b).elim⟩,
    fun t g => (no t g).elim⟩

theorem allChoices : (∃ e s, spec e s) ↔ ∀ n, ¬bad n := by
  constructor
  · rintro ⟨e,s,g⟩
    exact ((reduction e s).mp g).2
  · intro h
    exact ⟨none,0,(reduction none 0).mpr ⟨fun _ => by decide,h⟩⟩

end TM17.Turn.Branch.Sensor
#print axioms TM17.Turn.Branch.Sensor.exactly
#print axioms TM17.Turn.Branch.Sensor.reduction
#print axioms TM17.Turn.Branch.Sensor.allChoices
