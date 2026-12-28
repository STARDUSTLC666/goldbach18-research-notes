import CostUnique56
/-! Terminal times transfer between different routings. It is enough
to compare answers on the finite set of values below the final sum. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Goldbach18.Port56
open Cross49
variable {f g : Plug} {p q n t : ℕ} {P Q : ℕ → Prop}

lemma Test.same_both (a : Test f P) (b : Test f Q) (hq : 2≤q) :
    (P 2 ∧ P q ↔ Q 2 ∧ Q q) := by
  have u := a.updates 2 q le_rfl hq
  have v := b.updates 2 q le_rfl hq
  have x := a.progress.exclusive hq
  constructor
  · intro h
    by_contra z
    exact x ⟨u.1 h,v.2 z⟩
  intro h
  by_contra z
  exact x ⟨v.1 h,u.2 z⟩

lemma Test.same_after_two (a : Test f P) (b : Test f Q) (two : Q 2) (hq : 2≤q) :
    P q ↔ Q q := by
  have p2 := ((a.same_both b le_rfl).mpr ⟨two,two⟩).1
  have w := a.same_both b hq
  exact ⟨fun y => (w.mp ⟨p2,y⟩).2,fun z => (w.mpr ⟨two,z⟩).2⟩

namespace Clock
variable (c : Clock f) (d : Clock g)

lemma aligned {x y : Config 18} {s : ℕ}
    (a : run (board f) x s=some y) (b : run (board g) x s=some y)
    (h : run (board f) x t=some (output 17 n))
    (smaller : ∀ i, t=s+i → run (board f) y i=some (output 17 n) →
      run (board g) y i=some (output 17 n)) :
    run (board g) x t=some (output 17 n) := by
  obtain ⟨i,e,j⟩ := after (halt f _) h a
  have w := smaller i e j
  rw [e,run_add,b]
  exact w

theorem transfer (agree : ∀ i, 2 ≤ i → i+2 ≤ n → (c.passes i ↔ d.passes i))
    (hp : 1≤p) (hq : 2≤q) (h : run (board f) (pair 14 p q) t=some (output 17 n)) :
    run (board g) (pair 14 p q) t=some (output 17 n) := by
  induction t using Nat.strong_induction_on generalizing p q with
  | ind t ih =>
    by_cases w : p=1
    · subst p
      apply aligned (unit f q) (unit g q) h
      intro i eq last
      obtain ⟨j,v,_⟩ := after (halt f (q+1)) (unit f q) h
      have : i=0 := by omega
      subst i
      exact last
    have a : 2≤p := by omega
    obtain ⟨k,s⟩ := c.asTest.progress.finish hp hq h (halt f n)
    have len := Unit51.length_eq s
    have sameP := agree p a (by omega)
    have sameQ := agree q hq (by omega)
    by_cases u : c.passes p
    · by_cases v : c.passes q
      · apply aligned (c.merge a hq u v) (d.merge a hq (sameP.mp u) (sameQ.mp v)) h
        intro i eq last
        exact ih i (by omega) (by omega) le_rfl last
      apply aligned (c.second a hq u v) (d.second a hq (sameP.mp u) (mt sameQ.mpr v)) h
      intro i eq last
      exact ih i (by omega) (by omega) (by omega) last
    apply aligned (c.first a hq u) (d.first a hq (mt sameP.mpr u)) h
    intro i eq last
    exact ih i (by omega) (by omega) (by omega) last

theorem copy (agree : ∀ i, 2 ≤ i → i+2 ≤ n → (c.passes i ↔ d.passes i))
    (two : c.passes 2) (two' : d.passes 2)
    (h : run (board f) (blank 5) t=some (output 17 n)) :
    run (board g) (blank 5) t=some (output 17 n) := by
  apply aligned (c.start32 two) (d.start32 two') h
  intro i _ last
  exact c.transfer d agree (by decide) le_rfl last

end Clock

theorem Routed.boot32 (hf : Routed f) (a : Test f P) (two : P 2) :
    run (board f) (blank 5) 32=some (pair 14 2 2) :=
  hf.clock.start32 ((hf.clock.asTest.same_after_two a two le_rfl).mpr two)

theorem Routed.timed (hf : Routed f) (hg : Routed g) (a : Test f P) (b : Test g Q)
    (two : P 2) (two' : Q 2)
    (agree : ∀ i, 2 ≤ i → i+2 ≤ n → (P i ↔ Q i))
    (h : run (board f) (blank 5) t=some (output 17 n)) :
    run (board g) (blank 5) t=some (output 17 n) := by
  have left {i : ℕ} (lo : 2 ≤ i) := hf.clock.asTest.same_after_two a two lo
  have right {i : ℕ} (lo : 2 ≤ i) := hg.clock.asTest.same_after_two b two' lo
  exact hf.clock.copy hg.clock (fun i lo hi =>
    (left lo).trans ((agree i lo hi).trans (right lo).symm))
    ((left le_rfl).mpr two) ((right le_rfl).mpr two') h

theorem Routed.copy_terminal (hf : Routed f) (hg : Routed g)
    (a : Test f P) (b : Test g P) (two : P 2) :
    run (board f) (blank 5) t=some (output 17 n) ↔
    run (board g) (blank 5) t=some (output 17 n) :=
  ⟨hf.timed hg a b two two (fun _ _ _ => Iff.rfl),
    hg.timed hf b a two two (fun _ _ _ => Iff.rfl)⟩

end Goldbach18.Port56
#print axioms Goldbach18.Port56.Clock.transfer
#print axioms Goldbach18.Port56.Routed.boot32
#print axioms Goldbach18.Port56.Routed.timed
#print axioms Goldbach18.Port56.Routed.copy_terminal
