import HalfRun
/-! Read from the nearest frame to the farthest. No stored size, fuel,
round count, or end marker other than the blank suffix is needed. -/
set_option autoImplicit false
namespace TM103.Half
open ZeroStart

abbrev Stream := ℕ → Bool
def tape (r : Bits) : Stream := fun i => r.getD i false
def pop (q : ℕ) (f : Stream) : Stream := fun i => f (q+2+i)

inductive Parses : ℕ → Stream → ℕ → Prop where
  | endOf {q : ℕ} {f : Stream} (blank : (f 0 || f 1) = false) : Parses q f q
  | more {q n : ℕ} {f : Stream} (live : (f 0 || f 1) = true)
      (next : Parses (2*q+(f 0).toNat) (pop q f) n) : Parses q f n

theorem unique {q n m : ℕ} {f : Stream} (a : Parses q f n) (b : Parses q f m) :
    n = m := by
  induction a generalizing m with
  | endOf blank => cases b with
    | endOf => rfl
    | more live => simp [blank] at live
  | more live _ ih => cases b with
    | endOf blank => simp [blank] at live
    | more _ next => exact ih next

theorem skip (b : Bool) (q : ℕ) (r : Bits) :
    pop q (tape (frame b q r)) = tape r := by
  funext i
  change (b::pad true q (false::r)).getD (q+2+i) false = _
  rw [show q+2+i=q+(i+1)+1 by omega]
  change (pad true q (false::r)).getD (q+(i+1)) false = _
  suffices ∀ a : ℕ, (pad true a (false::r)).getD (a+(i+1)) false = tape r i by exact this q
  intro a
  induction a with
  | zero => rw [Nat.zero_add];rfl
  | succ a ih => rw [pad_s,Nat.succ_add];exact ih

theorem pull (n m : ℕ) (pos : 0 < n) (r : Bits) (h : Parses n (tape r) m) :
    Parses (n/2) (tape (frame (n%2 == 1) (n/2) r)) m := by
  apply Parses.more
  · by_cases e : n/2 = 0
    · rw [e,show n%2=1 by omega];rfl
    · obtain ⟨a,e⟩ : ∃ a, n/2=a+1 := ⟨n/2-1,by omega⟩
      rw [e]
      unfold frame
      rw [pad_s]
      change (_ || true) = true
      exact Bool.or_true _
  · rw [skip]
    change Parses (2*(n/2)+(n%2 == 1).toNat) (tape r) m
    by_cases e : n%2 = 1
    · rw [e];change Parses (2*(n/2)+1) _ _
      rwa [show 2*(n/2)+1=n by omega]
    · rw [show n%2=0 by omega];change Parses (2*(n/2)+0) _ _
      rwa [show 2*(n/2)+0=n by omega]

theorem decodeAux (n m : ℕ) (r : Bits) (h : Parses n (tape r) m) :
    Parses 0 (tape (emit n r)) m := by
  induction n using Nat.strong_induction_on generalizing r with
  | ind n ih =>
    rw [emit]
    by_cases e : n=0
    · subst n;exact h
    rw [ite_eq_right e]
    exact ih _ (by omega) _ (pull n m (by omega) _ h)

theorem decode (n : ℕ) : Parses 0 (tape (emit n [])) n :=
  decodeAux _ _ _ (.endOf rfl)

theorem injective {n m : ℕ} (e : SameBits (emit n []) (emit m [])) : n=m := by
  have h := decode n
  rw [show tape (emit n []) = tape (emit m []) from funext e] at h
  exact unique h (decode m)
end TM103.Half
#print axioms TM103.Half.decode
#print axioms TM103.Half.injective
