import MotionTape
/-! Resolve one first read either way, without fixing the rest of the tape. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace Cut104
open ZeroStart
variable {σ : Type} {m : Rules σ} {z w : Sample} {i k : ℕ}

def sameMoves (z w : Sample) (i : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => ((writeBit z i == writeBit w i) && (direction z i == direction w i)) &&
      sameMoves z w (i+1) k

theorem swap (s : σ) (x : ℤ → Bool) (h : sameMoves z w i k=true) :
    follows z m s x i k = follows w m s x i k := by
  induction k generalizing s x i with
  | zero => rfl
  | succ k ih =>
    rw [sameMoves] at h
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    rw [follows,follows]
    cases e : m s (x 0) with
    | none => rfl
    | some a =>
      obtain ⟨b,d,q⟩ := a
      simp only [h.1.1,h.1.2,ih _ _ h.2]

def pin (j : ℕ) (b : Bool) : Hints := List.replicate j none ++ [some b]
theorem onlyPin (j i : ℕ) (a b : Bool) (h : (pin j a).getD i none=some b) :
    i=j ∧ b=a := by
  induction j generalizing i with
  | zero =>
    cases i with
    | zero => exact ⟨rfl,(Option.some.inj h).symm⟩
    | succ i =>
      change ([] : Hints).getD i none=some b at h
      simp at h
  | succ j ih =>
    unfold pin at h
    rw [List.replicate_succ,List.cons_append] at h
    cases i with
    | zero => contradiction
    | succ i =>
      obtain ⟨e,g⟩ := ih i h
      exact ⟨congrArg Nat.succ e,g⟩

theorem pinCover (x : ℤ → Bool) (j : ℕ) : Covers [] (pin j (x (.ofNat j))) x := by
  intro i b h
  cases i with
  | negSucc k => simp [atCell] at h
  | ofNat k =>
    obtain ⟨e,rfl⟩ := onlyPin j k _ b h
    rw [e]

def TotalForces (z : Sample) := ∀ (m : Machine 16) (s : Fin 16) (x : ℤ → Bool),
  Emits z m s x → ∀ q b, m q b ≠ none

def Denied (z : Sample) := ∀ (m : Machine 16) (q : Q) (_ : ∃ a b, m a b=none),
    ¬ Consistent z m q

theorem byCases (z w : Sample) (j : ℕ)
    (sz : w.size=z.size) (eq : sameMoves z w 16 z.size=true)
    (a : test z [] (pin j false) 16 z.size=true)
    (b : test w [] (pin j true) 16 w.size=true)
    (no0 : Denied z) (no1 : Denied w) : TotalForces z := by
  intro m s x ok q v e
  have c := pinCover x j
  cases h : x (.ofNat j) with
  | false =>
    rw [h] at c
    obtain ⟨f,_,follows0⟩ := toSeq z m z.size 16 s x _ _ c ok a
    exact no0 m f ⟨q,v,e⟩ follows0
  | true =>
    rw [h] at c
    have u : Emits w m s x := by
      unfold Emits
      rw [sz,←swap _ _ eq]
      exact ok
    obtain ⟨f,_,follows1⟩ := toSeq w m w.size 16 s x _ _ c u b
    exact no1 m f ⟨q,v,e⟩ follows1

end Cut104
#print axioms Cut104.byCases
