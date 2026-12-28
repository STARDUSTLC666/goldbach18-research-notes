import PatchLift60
/-! To retain a common core of 25 entries, a repair must replace
at least one of two specific pairs of read-zero instructions. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000
namespace Goldbach18.Patch60
open Cross49 Finset
variable {k : ℕ} {M : Machine k} {e : Fin 17 → Fin k} {z : Fin k}

def core : Finset ℕ := range 34 \ {0,2,8,11,16,12,20,22,24}
theorem count : core.card=25 := by decide +kernel

def slot (i : Fin 17) (b : Bool) := 2*i.val + b.toNat
def Same (M : Machine k) (e : Fin 17 → Fin k) (j : ℕ) :=
  ∀ s b w d t, slot s b=j → act Compact60.tm s b=some (w,d,t) →
    act M (e s) b=some (w,d,e t)
def Keep (M : Machine k) (e : Fin 17 → Fin k) :=
  ∀ j ∈ core, Same M e j

def part (u v : ℕ) : Machine 17 := fun i =>
  let take := fun b =>
    if slot i b ∈ core ∨ slot i b=u ∨ slot i b=v then act Compact60.tm i b else none
  (take false,take true)

lemma extendsPart {u v : ℕ} (h : Keep M e) (a : Same M e u) (b : Same M e v) :
    Extends (part u v) M e := by
  intro s i w d t r
  have x : act (part u v) s i =
      if slot s i ∈ core ∨ slot s i=u ∨ slot s i=v then act Compact60.tm s i else none := by
    cases i <;> rfl
  rw [x] at r
  split at r
  next eq =>
    rcases eq with m|m|m
    · exact h _ m _ _ _ _ _ rfl r
    · exact a _ _ _ _ _ m r
    exact b _ _ _ _ _ m r
  contradiction

theorem witnesses :
    check (part 12 22) 14 14 (.meet 2 25 174 27 2 0)=true ∧
    check (part 12 24) 14 14 (.meet 2 35 234 37 2 0)=true ∧
    check (part 20 22) 14 14 (.meet 3 25 180 28 2 0)=true ∧
    check (part 20 24) 14 14 (.meet 3 35 240 38 2 0)=true := by decide +kernel

theorem repair (v : Valid M (e 14) z) (h : Keep M e) :
    (¬Same M e 12 ∧ ¬Same M e 20) ∨ (¬Same M e 22 ∧ ¬Same M e 24) := by
  by_contra! bad
  have x : Same M e 12 ∨ Same M e 20 := by tauto
  have y : Same M e 22 ∨ Same M e 24 := by tauto
  rcases x with a|a <;> rcases y with b|b
  · exact (extendsPart h a b).excluded witnesses.1 v
  · exact (extendsPart h a b).excluded witnesses.2.1 v
  · exact (extendsPart h a b).excluded witnesses.2.2.1 v
  exact (extendsPart h a b).excluded witnesses.2.2.2 v

end Goldbach18.Patch60
#print axioms Goldbach18.Patch60.count
#print axioms Goldbach18.Patch60.witnesses
#print axioms Goldbach18.Patch60.repair
