import Splice
/-! Leave Q1 free, but keep B0 and C1. Only the wrap and grow test remain. -/
set_option autoImplicit false
set_option maxHeartbeats 100000000
set_option maxRecDepth 16000
namespace Splice100
open S Test

def entryPart : Partial :=
  patch (patch (part true) (B,false) (some (false,false,C)))
    (C,true) (some (true,false,G))

def pair (m : Table) : Prop := ∀ b ∈ [grow,wrap], ∃ n, reaches m (goal b) (start b) n

def reject (p : Partial) : Nat → Bool
  | 0 => false
  | n+1 =>
    match check p [grow,wrap] with
    | .no => true
    | .ask k => values.all fun a => reject (patch p k a) n
    | _ => false

theorem check_list {m : Table} {p : Partial} (h : Covers m p) (tests : List Test)
    (j : ∀ b ∈ tests, ∃ n, reaches m (goal b) (start b) n) : check p tests ≠ .no := by
  induction tests with
  | nil => intro eq; contradiction
  | cons i xs ih =>
    obtain ⟨n,hb⟩ := j i List.mem_cons_self
    have a := probe_ok (past:=[]) h (by simp [earlier]) hb 20
    rw [check]
    split
    · exact ih (fun b u => j b (List.mem_cons_of_mem _ u))
    next => exact a

theorem pair_ok {m : Table} {p : Partial} (h : Covers m p) (j : pair m)
   (fuel : Nat) : reject p fuel = false := by
  induction fuel generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [reject]
    split
    next e => exact (check_list h _ j e).elim
    next k _ =>
      apply Bool.eq_false_iff.mpr
      intro test
      have t := List.all_eq_true.mp test (m k) (member _)
      have ok : Covers m (patch p k (m k)) := by
        intro b a e
        unfold patch at e
        split at e
        next be => exact be.symm ▸ Option.some.inj e
        next => exact h _ _ e
      rw [ih ok] at t
      contradiction
    · rfl

theorem pair_gate : reject entryPart 5=true := by decide +kernel

theorem noPair (m : Table) (h : Covers m entryPart) : ¬pair m := by
  intro j
  have e := pair_ok h j 5
  rw [pair_gate] at e
  contradiction

end Splice100
#print axioms Splice100.noPair
