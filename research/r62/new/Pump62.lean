import Cards62
/-! Excluding a computation with an indefinitely repeatable local rule.
The uninspected suffix may change in every round. -/
set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 2000
namespace Goldbach18.Change62
open Cross49 Seed54 Patch60 Masks61

abbrev Triple := Digit × Digit × Digit
def sealedPlan (s : Start) (u : Triple) := fill s (some u.1,some u.2.1,some u.2.2)
def key (w : Word) : Triple := (w 22,w 24,w 34)
def model (u : Triple) := machine (partialWord (sealedPlan .mid u))

variable {s : Start} {z : Fin 18} {w : Word} {u : Triple}

lemma sealedSpace (h : w ∈ space (plan s false true)) : w ∈ space (sealedPlan s (key w)) :=
  extend (x:=(some (w 22),some (w 24),some (w 34))) h (.inr rfl) (.inr rfl) (.inr rfl)

def Pumps (u : Triple) : Prop :=
  ∃ (n k : ℕ) (t : Bits → Tape 18) (r : Bits), 0<k ∧
    snap (model u) 14 5 2 n=some (t r) ∧
    ∀ x, ∃ y, iterate (model u) (t x) k=some (t y)

theorem noPump (h : w ∈ space (plan .mid false true))
    (g : Pumps (key w)) : ¬Valid (machine w) 14 z := by
  intro v
  obtain ⟨n,k,t,r,hk,e,hg⟩ := g
  have ext : Extends (model (key w)) (machine w) id := covered (w:=w) (P:=sealedPlan .mid (key w)) (sealedSpace (s:=.mid) (w:=w) h)
  obtain ⟨l,d,_,stop⟩ := upper (p:=5) (q:=2) v (by decide) (by decide) (.inr rfl)
  have reach : ∀ i : ℕ, ∃ j x, i≤j ∧
      run (machine w) (pair 14 5 2) j=some (view (t x)) := by
    intro i
    induction i with
    | zero => exact ⟨n,r,Nat.zero_le _,ext.run (correct e)⟩
    | succ i ih =>
      obtain ⟨j,x,le,f⟩ := ih
      obtain ⟨y,a⟩ := hg x
      refine ⟨j+k,y,by omega,?_⟩
      rw [run_add,f]
      exact ext.run (iterate_sound a)
  obtain ⟨j,x,le,f⟩ := reach (l+1)
  obtain ⟨m,a,_⟩ := after (v.stops _) stop f
  omega

end Goldbach18.Change62
#print axioms Goldbach18.Change62.sealedSpace
#print axioms Goldbach18.Change62.noPump
