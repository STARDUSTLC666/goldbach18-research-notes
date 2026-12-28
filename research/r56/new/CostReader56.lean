import Route56
/-! Read the seven rightward transitions directly from an 18-state
table. A failed scan may choose C or P for its first move to the left. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Goldbach18.Port56
variable {f : Plug}

structure Clock (f : Plug) where
  next : Fin 7 → Fin 7
  take : Fin 7 → Bool
  on : ∀ i, act (board f) (names i) true = some (true,true,names (next i))
  off : ∀ i, if take i then act (board f) (names i) false=some (false,true,14)
    else act (board f) (names i) false=some (false,false,2) ∨
      act (board f) (names i) false=some (false,false,15)

/-- Return a slot from a G,H,I,K,L,M,N target. The value on other
targets is immaterial, as shown by the use of the routing hypotheses. -/
def slotOf (a : Option (Move 18)) : Fin 7 :=
  match a with
  | none => 0
  | some (_,_,q) =>
    match q.val with
    | 7 => 1
    | 8 => 2
    | 10 => 3
    | 11 => 4
    | 12 => 5
    | 13 => 6
    | _ => 0

theorem decode_slot : ∀ i, slotOf (some (true,true,names i))=i := by decide +kernel

def Routed.clock (h : Routed f) : Clock f where
  next i := slotOf (act (board f) (names i) true)
  take i := decide (act (board f) (names i) false=some (false,true,14))
  on i := by
    obtain ⟨j,e⟩ := h.1 i
    rw [e,decode_slot]
  off i := by
    simp only [decide_eq_true_eq]
    split
    · assumption
    · exact (h.2 i).resolve_left (by assumption)

namespace Clock
variable (c : Clock f)

include c in
theorem routed : Routed f := by
  exact ⟨fun i => ⟨c.next i,c.on i⟩,fun i => by
    have z := c.off i
    split at z
    · exact .inl z
    · exact .inr z⟩

theorem accepts (i : Fin 7) (h : c.take i=true) :
    act (board f) (names i) false=some (false,true,14) := by
  have g := c.off i
  rwa [ite_eq_left h] at g

theorem rejects (i : Fin 7) (h : ¬c.take i=true) :
    act (board f) (names i) false=some (false,false,2) ∨
      act (board f) (names i) false=some (false,false,15) := by
  have g := c.off i
  rwa [ite_eq_right h] at g

theorem identified (h : Routed f) :
    h.clock.next=c.next ∧ h.clock.take=c.take := by
  constructor
  · funext i
    change slotOf (act (board f) (names i) true)=_
    rw [c.on,decode_slot]
  funext i
  change decide (act (board f) (names i) false=some (false,true,14))=_
  by_cases g : c.take i=true
  · rw [c.accepts i g,g];rfl
  rcases c.rejects i g with z|z <;> rw [z,Bool.eq_false_iff.mpr g] <;> rfl

theorem finish_no (i : Fin 7) (a : ℕ) (l r : Bits) (h : ¬c.take i=true) :
    Go (board f) (a+5) (R (names i) (one (a+3) (false::l)) (false::r)) (bad a l r) := by
  have finish (z : Fin 18) (s : act (board f) (names i) false=some (false,false,z))
      (u : act (board f) z true=some (true,false,2)) :
      Go (board f) (a+5) (R (names i) (one (a+3) (false::l)) (false::r)) (bad a l r) := by
    have x := Go.stepL s (one (a+3) (false::l)) r
    have y := Go.stepL u (one (a+2) (false::l)) (false::r)
    have m := Go.sweepL (show act (board f) 2 true=some (true,false,2) from rfl)
      (a+2) (false::l) (true::false::r)
    rw [rep_push] at m
    have e := Go.stepL (show act (board f) 2 false=some (false,false,15) from rfl)
      l (one (a+3) (false::r))
    exact (((x.plus y).plus m).plus e).time (by omega)
  rcases c.rejects i h with v|v
  · exact finish 2 v rfl
  exact finish 15 v rfl

def reader : Reader f 7 where
  code := names
  first := 0
  next := c.next
  take := c.take
  firstAt := rfl
  read i l r := Run.ofGo (Go.stepR (c.on i) l r)
  finish i a l r := by
    split
    · rename_i yes
      exact Run.ofGo (Go.stepR (c.accepts i yes) (one (a+3) (false::l)) r)
    rename_i no
    exact Run.ofGo (c.finish_no i a l r no)

abbrev slot := c.reader.slot
def passes (n : ℕ) : Prop := c.take (c.slot (n-2))=true

theorem asTest : Test f c.passes := c.reader.test

theorem start32 (h : c.passes 2) :
    run (board f) (blank 5) 32=some (pair 14 2 2) := boot32 f (c.accepts 0 h)

end Clock
end Goldbach18.Port56
#print axioms Goldbach18.Port56.Routed.clock
#print axioms Goldbach18.Port56.Clock.identified
#print axioms Goldbach18.Port56.Clock.asTest
#print axioms Goldbach18.Port56.Clock.start32
