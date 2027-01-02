import LiveRules
import SmallSamples
import Intrinsic
/-! If any action is possible after the sample, the accumulated tape
constraints certify the existence of a final enabled read. -/
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
namespace Cut104

theorem seqLast (z : Sample) (m : Machine 16) (k i : ℕ) (s : Fin 16) (x : ℤ → Bool)
    (l r : Hints) (c : Covers l r x) (a : Act)
    (h : plays m s x (word z i k ++ [a]))
    (g : test z l r i (k+1)=true) (last : known z (i+k)=true) :
    ∃ q : Q, q i=s ∧ (m (q (i+k)) (readBit z (i+k))).isSome=true ∧
      ∀ j, i ≤ j → j < i+k → known z j=true →
      m (q j) (readBit z j)=some (writeBit z j,direction z j,q (j+1)) := by
  induction k generalizing i s x l r with
  | zero =>
    rw [word,List.nil_append,plays] at h
    obtain ⟨u,e,_⟩ := h
    rw [test] at g
    rw [Nat.add_zero] at last
    have b0 : r.headD none = some (readBit z i) := by simpa [last,test] using g
    have center : atCell l r 0 = r.headD none := List.headD_eq_getD.symm
    refine ⟨fun _ => s,rfl,?_,fun _ _ _ => by omega⟩
    rw [Nat.add_zero,←c _ _ (center.trans b0),e];rfl
  | succ k ih =>
    rw [word,List.cons_append,plays] at h
    obtain ⟨u,e,run⟩ := h
    rw [test] at g
    simp only [Bool.and_eq_true] at g
    have eq : i+1+k=i+(k+1) := by omega
    obtain ⟨q,b,live,steps⟩ := ih (i+1) _ _ _ _ (keep c _ _) run g.2 (eq.symm ▸ last)
    rw [eq] at live steps
    refine ⟨fun j => if j=i then s else q j,by simp,?_,?_⟩
    · simpa using live
    intro j hj hi kn
    simp only [ite_eq_right (by omega : ¬ j+1=i)]
    rcases hj.eq_or_lt with same|lt
    · subst j
      have b0 : r.headD none = some (readBit z i) := by simpa [kn] using g.1
      have center : atCell l r 0 = r.headD none := List.headD_eq_getD.symm
      rw [ite_eq_left (rfl : i=i),b,←c _ _ (center.trans b0)]
      exact e
    rw [ite_eq_right (by omega : ¬ j=i)]
    exact steps _ (by omega) (by omega) kn

theorem bothPins (x : ℤ → Bool) :
    Covers (pin 4 (x (-5))) (pin 3 (x 3)) x := by
  intro i b h
  cases i with
  | negSucc k =>
    obtain ⟨e,rfl⟩ := onlyPin 4 k _ b h
    rw [e];rfl
  | ofNat k =>
    obtain ⟨e,rfl⟩ := onlyPin 3 k _ b h
    rw [e];rfl

theorem sameWord {z w : Sample} {i k : ℕ} (h : sameMoves z w i k=true) :
    word z i k = word w i k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [sameMoves] at h
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    rw [word,word,h.1.1,h.1.2,ih h.2]

theorem pinsOK :
    known firstA 216=true ∧ test firstA [] (pin 3 true) 16 201=true ∧
    known firstB 216=true ∧ test firstB (pin 4 false) (pin 3 false) 16 201=true ∧
    known firstC 216=true ∧ test firstC (pin 4 true) (pin 3 false) 16 201=true ∧
    sameMoves firstB firstA 16 200=true ∧ sameMoves firstB firstC 16 200=true := by
  decide +kernel

end Cut104
#print axioms Cut104.seqLast
#print axioms Cut104.pinsOK
