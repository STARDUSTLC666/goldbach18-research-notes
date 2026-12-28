import SweepGrid57
import Force56
/-! Every sound accepting history for C(2,p) must have enough passes.
Each column may be modified on every pass. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace Goldbach18.Sweep57
open Port56
variable {σ : Type} {k m p : ℕ} {f : Plug}

/-- No completeness condition on other inputs is necessary. For a
nondeterministic model, every accepting derivation has to be sound. -/
theorem bound (g : Grid σ k m) (hp : 4 ≤ p) (run : g.Valid (p-3))
    (sound : ∀ q, p < q → q ≤ p+p*k^m → p ∣ q → ¬q.Prime → ¬g.Valid (q-3)) :
    p-3 < k^m := by
  by_contra! e
  obtain ⟨q, l, u, d, a, b⟩ := g.composite hp run e
  exact sound q l u d a b

/-- Even a finite list of composite controls suffices. -/
theorem on_table (g : Grid σ k m) (hf : Progress f) (hp : 4 ≤ p)
    (run : g.Valid (p-3))
    (accept : ∀ q, 4 ≤ q → g.Valid (q-3) → grows f 2 q)
    (ok : ∀ q, p < q → q ≤ p+p*k^m → p ∣ q → RightAtTwo f q) : p-3 < k^m := by
  apply bound g hp run
  intro q l u d bad e
  exact hf.exclusive (q:=q) (by omega)
    ⟨accept q (by omega) e, (ok q l u d).2 bad⟩

theorem through2650 (g : Grid σ 7 m) (hf : Progress f) (run : g.Valid 50)
    (accept : ∀ q, 4 ≤ q → g.Valid (q-3) → grows f 2 q)
    (ok : ∀ q, 53 < q → q ≤ 2650 → 53 ∣ q → RightAtTwo f q) : 3 ≤ m := by
  by_contra! e
  have h : 7^m ≤ 49 := by interval_cases m <;> decide
  have t := on_table g hf (by decide : 4 ≤ 53) run accept
    (fun q l u d => ok q l (by omega) d)
  omega

/-- This permits the accepting grid to depend on the input and requires
only that its own rule always implies growth across all lengths. -/
theorem no_bounded_family (k M : ℕ) (rules : pairRules (board f) 14)
    (family : ∀ p, 4 ≤ p → p.Prime →
      ∃ (m : ℕ) (g : Grid σ k m), m ≤ M ∧ g.Valid (p-3) ∧
        ∀ q, 4 ≤ q → g.Valid (q-3) → grows f 2 q) : False := by
  obtain ⟨p, hp, pr⟩ := Nat.exists_infinite_primes ((k+1)^M+4)
  obtain ⟨m, g, hm, run, accept⟩ := family p (by omega) pr
  have t := on_table g (rules_progress rules) (show 4 ≤ p by omega) run accept
    (by
      intro q l _ _
      have h := rules 2 q le_rfl (by omega)
      exact ⟨fun a => h.1 ⟨Nat.prime_two,a⟩,fun a => h.2 (fun v => a v.2)⟩)
  have t1 : k^m ≤ (k+1)^m := Nat.pow_le_pow_left (by omega) _
  have t2 : (k+1)^m ≤ (k+1)^M := Nat.pow_le_pow_right (by omega) hm
  omega

end Goldbach18.Sweep57
#print axioms Goldbach18.Sweep57.bound
#print axioms Goldbach18.Sweep57.on_table
#print axioms Goldbach18.Sweep57.through2650
#print axioms Goldbach18.Sweep57.no_bounded_family
