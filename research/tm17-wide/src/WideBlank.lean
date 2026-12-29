import WideOrbit
/-! On a completely blank tape every initial state is classified. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace TM17.Wide

def HaltAt (s : Fin 17) (t : ℕ) :=
  ∃ y, run machine (blank s) t=some y ∧ step machine y=none

def Alive (x : Config 17) := ∀ t, run machine x t≠none

def pad (s : Fin 17) := R s (zero 8 []) (zero 8 [])

theorem paddedBlank (s : Fin 17) : view (pad s)=blank s := by
  refine Prod.ext rfl ?_
  funext z
  cases z with
  | negSucc j => exact allZero_zero 8 allZero_nil j
  | ofNat j =>
    cases j with
    | zero => rfl
    | succ j => exact allZero_zero 7 allZero_nil j

private theorem west (t k : ℕ) (r : Bits) :
    Go machine t (L 6 (zero k []) r) (L 6 (zero (k-t) []) (one t r)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    apply ih.plus
    rw [show k-(t+1)=k-t-1 by omega]
    generalize k-t = n
    match n with
    | 0 | 1 | _+2 => rfl

private theorem east (t k : ℕ) (l : Bits) :
    Go machine (5*t) (R 3 (false::l) (zero k []))
      (R 3 (false::zero t l) (zero (k-t) [])) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Nat.mul_succ]
    apply ih.plus
    rw [show k-(t+1)=k-t-1 by omega]
    generalize k-t = n
    match n with
    | 0 | 1 | _+2 => rfl

private theorem aliveWest (s : Fin 17) (t k : ℕ) (r : Bits)
    (g : Go machine t (pad s) (L 6 (zero k []) r)) : Alive (blank s) := by
  rw [←paddedBlank]
  intro i bad
  have h := iterate_sound (g.plus (west i k r))
  rw [Nat.add_comm,run_add,bad] at h
  contradiction

private theorem aliveEast (s : Fin 17) (t k : ℕ) (l : Bits)
    (g : Go machine t (pad s) (R 3 (false::l) (zero k []))) : Alive (blank s) := by
  rw [←paddedBlank]
  intro i bad
  have h := iterate_sound (g.plus (east i k l))
  rw [show t+5*i=i+(t+4*i) by omega,run_add,bad] at h
  contradiction

theorem blankLive (s : Fin 17) (notB : s≠1) (notC : s≠2) (notK : s≠10) :
    Alive (blank s) := by
  have cases : s=0 ∨ s=3 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=7 ∨ s=8 ∨ s=9 ∨
      s=11 ∨ s=12 ∨ s=13 ∨ s=14 ∨ s=15 ∨ s=16 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact aliveEast 0 2 6 (true::zero 8 []) rfl
  · exact aliveEast 3 0 8 (zero 7 []) rfl
  · exact aliveWest 4 6 7 (zero 9 []) rfl
  · exact aliveWest 5 1 8 (zero 8 []) rfl
  · exact aliveWest 6 0 9 (zero 7 []) rfl
  · exact aliveEast 7 3 5 (true::zero 9 []) rfl
  · exact aliveEast 8 1 7 (zero 8 []) rfl
  · exact aliveWest 9 7 8 (zero 8 []) rfl
  · exact aliveWest 11 4 7 (zero 9 []) rfl
  · exact aliveEast 12 5 11 (zero 4 []) rfl
  · exact aliveEast 13 3 7 (zero 8 []) rfl
  · exact aliveEast 14 4 10 (zero 5 []) rfl
  · exact aliveEast 15 1 9 (zero 6 []) rfl
  · exact aliveEast 16 2 6 (zero 9 []) rfl

private theorem after {s : Fin 17} {t u : ℕ} (h : HaltAt s t) (gt : t<u) :
    run machine (blank s) u=none := by
  obtain ⟨x,f,g⟩ := h
  rw [show u=t+1+(u-t-1) by omega,run_add,run_add,f]
  change (step machine x).bind _=_
  rw [g]
  rfl

private theorem unique {s : Fin 17} {t u : ℕ} (h : HaltAt s t) (g : HaltAt s u) :
    t=u := by
  rcases lt_trichotomy t u with lt|eq|gt
  · obtain ⟨x,f,_⟩ := g
    rw [after h lt] at f
    contradiction
  · exact eq
  obtain ⟨x,f,_⟩ := h
  rw [after g gt] at f
  contradiction

theorem allBlank (s : Fin 17) (t : ℕ) :
    HaltAt s t ↔ (s=1 ∧ t=1) ∨ (s=2 ∧ t=0) ∨ (s=10 ∧ t=2) := by
  have f : HaltAt 1 1 := ⟨_,rfl,rfl⟩
  have g : HaltAt 2 0 := ⟨_,rfl,rfl⟩
  have h : HaltAt 10 2 := ⟨_,rfl,rfl⟩
  constructor
  · intro stop
    by_cases a : s=1
    · subst s;exact .inl ⟨rfl,unique stop f⟩
    by_cases b : s=2
    · subst s;exact .inr (.inl ⟨rfl,unique stop g⟩)
    by_cases c : s=10
    · subst s;exact .inr (.inr ⟨rfl,unique stop h⟩)
    exact (blankLive s a b c (t+1) (after stop (by omega))).elim
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact f
  · exact g
  · exact h

end TM17.Wide
#print axioms TM17.Wide.blankLive
#print axioms TM17.Wide.allBlank
