import Force56
/-! Real contexts only. The computation may consume both blocks at
once, and need not preserve either input length at the right exit.
Only their sum survives, with no constraint on the two new parts. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Goldbach18.Port56
open Cross48
variable {f : Plug} {P : ℕ → Prop}
def request (a b : ℕ) : Config 18 :=
  view (start a [false] (one (b+3) [false,false,false]))
def initialRequest : Config 18 := view (start 0 [true,false,false] [false,false])

def Allow (f : Plug) (n : ℕ) (x : Config 18) : Prop :=
  ∃ i j : ℕ, i+j=n ∧ Goes (board f) x (view (right i j [] [false,false]))
def Deny (f : Plug) (p q : ℕ) (x : Config 18) : Prop :=
  Goes (board f) x (view (left p q [] [false,false]))

structure Joint (f : Plug) (P : ℕ → Prop) : Prop where
  initial : Allow f 2 initialRequest
  yes : ∀ a b, P (a+2) ∧ P (b+2) → Allow f (a+2+(b+2)) (request a b)
  no : ∀ a b, ¬(P (a+2) ∧ P (b+2)) → Deny f (a+2) (b+2) (request a b)

lemma fixed_start (h : act (board f) 6 false=some (false,true,14)) : Allow f 2 initialRequest := by
  have x := Go.stepR h [true,true,true,false,true,false,false] [false,false]
  exact ⟨0,2,rfl,1,iterate_sound x⟩

lemma runReal {x y : Tape 18} (h : Run (board f) x y) : Goes (board f) (view x) (view y) := by
  obtain ⟨t,v⟩ := h
  exact ⟨t,iterate_sound v⟩

theorem Test.joint (h : Test f P) (two : P 2) : Joint f P where
  initial := ⟨0,2,rfl,runReal (h.yes 0 [true,false,false] [false,false] two)⟩
  yes a b w := by
    have x := h.yes a [false] (one (b+3) [false,false,false]) w.1
    have y := (Run.ofGo (beginTest f b (one (a+3) [false,false]) [false,false])).trans
      (h.yes b _ _ w.2)
    exact ⟨a+2,b+2,rfl,runReal (x.trans y)⟩
  no a b w := by
    have z := Run.ofGo (Go.stepR (show act (board f) 15 false=some (false,true,14) from rfl)
      [] (false::one (a+3) (false::one (b+3) [false,false,false])))
    by_cases u : P (a+2)
    · have x := h.yes a [false] (one (b+3) [false,false,false]) u
      have y := (Run.ofGo (beginTest f b (one (a+3) [false,false]) [false,false])).trans
        (h.no b _ _ (fun v => w ⟨u,v⟩))
      have s := Run.ofGo (across f (a+2) [false] (false::one (b+3) [false,false,false]))
      exact runReal (((x.trans y).trans s).trans z)
    exact runReal ((h.no a [false] (one (b+3) [false,false,false]) u).trans z)

lemma hand {x y z : Config 18} (u : reaches (board f) x y) (v : Goes (board f) y z) :
    reaches (board f) x z := by
  obtain ⟨i,h,e⟩ := u
  obtain ⟨j,g⟩ := v
  exact ⟨i+j,by omega,by rw [run_add,e];exact g⟩

lemma beginPair (f : Plug) (a b : ℕ) :
    reaches (board f) (pair 14 (a+2) (b+2)) (request a b) := by
  have x : Go (board f) 3 (pairTape 14 (a+2) (b+2) [false] [false,false])
      (start a [false] (one (b+3) [false,false,false])) := rfl
  have u := iterate_sound x
  rw [view_pairTape (allZero_cons allZero_nil) (allZero_cons (allZero_cons allZero_nil))] at u
  exact ⟨3,by decide,u⟩

theorem Allow.merge {n : ℕ} {x y : Config 18} (h : Allow f n y)
    (r : reaches (board f) x y) : reaches (board f) x (pair 14 n 2) := by
  obtain ⟨i,j,rfl,z⟩ := h
  have w := iterate_sound (combined f i j [] [])
  rw [view_pairTape (allZero_cons allZero_nil) allZero_nil] at w
  exact hand r (z.trans ⟨_,w⟩)

namespace Joint
variable (h : Joint f P)
include h

theorem boot : reaches (board f) (blank 5) (pair 14 2 2) := by
  have x := iterate_sound (bootFirst f)
  rw [empty] at x
  exact h.initial.merge ⟨9,by decide,x⟩

theorem updates (p q : ℕ) (hp : 2≤p) (hq : 2≤q) :
    (P p ∧ P q → grows f p q) ∧ (¬(P p ∧ P q) → drops f p q) := by
  obtain ⟨a,rfl⟩ : ∃ a,p=a+2 := ⟨p-2,by omega⟩
  obtain ⟨b,rfl⟩ : ∃ b,q=b+2 := ⟨q-2,by omega⟩
  refine ⟨fun w => (h.yes a b w).merge (beginPair f a b),?_⟩
  intro w
  have x := iterate_sound (ordinary f (a+1) (b+2) [] [false,false])
  rw [view_pairTape (allZero_cons allZero_nil) (allZero_cons (allZero_cons allZero_nil))] at x
  exact hand (beginPair f a b) ((h.no a b w).trans ⟨_,x⟩)

theorem spec_iff : Spec (board f) 5 14 17 ↔ ∀ n, 2≤n → (P n ↔ n.Prime) := by
  constructor
  · intro s
    have e (n : ℕ) (hn : 2≤n) : P 2 ∧ P n ↔ n.Prime := by
      have a := h.updates 2 n le_rfl hn
      have b := s.rules 2 n le_rfl hn
      have x := (rules_progress s.rules).exclusive hn
      constructor
      · intro w
        by_contra y
        exact x ⟨a.1 w,b.2 (fun t => y t.2)⟩
      intro w
      by_contra y
      exact x ⟨b.1 ⟨Nat.prime_two,w⟩,a.2 y⟩
    have first := ((e 2 le_rfl).mpr Nat.prime_two).1
    intro n hn
    exact ⟨fun t => (e n hn).mp ⟨first,t⟩,fun t => ((e n hn).mpr t).2⟩
  intro e
  refine ⟨by decide,h.boot,?_,fun q _ => ⟨6,by decide,unit f q⟩,halt f⟩
  intro p q a b
  have u := h.updates p q a b
  rw [e p a,e q b] at u
  exact u
end Joint

theorem joint_complete (h : Joint f Nat.Prime) : Spec (board f) 5 14 17 :=
  h.spec_iff.mpr (fun _ _ => Iff.rfl)

end Goldbach18.Port56
#print axioms Goldbach18.Port56.Test.joint
#print axioms Goldbach18.Port56.Joint.spec_iff
#print axioms Goldbach18.Port56.joint_complete
