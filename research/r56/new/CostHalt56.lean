import CostSeed56
/-! Full blank-to-output equivalence from equality of the finite
answer prefix 2,...,n-2. This also covers initial rejection of 2. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace Goldbach18.Port56
variable {f g : Plug} {a n t : ℕ}

theorem Routed.start_iff (h : Routed f) :
    run (board f) (blank 5) t=some (pair 14 2 2) ↔
    act (board f) 6 false=some (false,true,14) ∧ t=32 := by
  rw [h.clock.start_iff]
  change (decide (act (board f) 6 false=some (false,true,14))=true ∧ t=32 ↔ _)
  simp

namespace Clock
variable (c : Clock f) (d : Clock g)

theorem seed_transfer (agree : ∀ i, 2 ≤ i → i+2 ≤ n → (c.passes i ↔ d.passes i))
    (h : run (board f) (probe a) t=some (output 17 n)) :
    run (board g) (probe a) t=some (output 17 n) := by
  induction t using Nat.strong_induction_on generalizing a with
  | ind t ih =>
    have m := c.probe_floor h
    have e := agree (a+2) (by omega) (by omega)
    by_cases w : c.passes (a+2)
    · apply aligned (c.open_probe a w) (d.open_probe a (e.mp w)) h
      intro i _ s
      exact c.transfer d agree (by omega) le_rfl s
    apply aligned (c.skip a w) (d.skip a (mt e.mpr w)) h
    intro i eq s
    exact ih i (by omega) s

theorem blank_transfer (agree : ∀ i, 2 ≤ i → i+2 ≤ n → (c.passes i ↔ d.passes i)) :
    run (board f) (blank 5) t=some (output 17 n) ↔
    run (board g) (blank 5) t=some (output 17 n) := by
  constructor
  · intro h
    apply aligned (beginProbe f) (beginProbe g) h
    intro _ _ w
    exact c.seed_transfer d agree w
  intro h
  apply aligned (beginProbe g) (beginProbe f) h
  intro _ _ w
  exact d.seed_transfer c (fun i lo hi => (agree i lo hi).symm) w

theorem probes (r : ℕ) (yes : c.passes (2*r+2))
    (h : ∀ i, i<r → ¬c.passes (2*i+2)) : r<7 := by
  by_contra! hi
  let z : Fin 8 → Fin 7 := fun i => c.slot (2*i.val)
  have inj : Function.Injective z := by
    have apart {i j : Fin 8} (lt : i<j) (e : z i=z j) : False := by
      have low : i.val<j.val := lt
      have x := c.reader.congr _ _ (show c.reader.slot (2*i.val)=c.reader.slot (2*j.val) from e)
        (2*(r-j.val))
      rw [show 2*j.val+2*(r-j.val)=2*r by omega,←Nat.mul_add] at x
      apply h (i.val+(r-j.val)) (by omega)
      change c.take (c.reader.slot (2*(i.val+(r-j.val))))=true
      rw [x]
      exact yes
    intro i j e
    rcases lt_trichotomy i j with u|u|u
    · exact (apart u e).elim
    · exact u
    exact (apart u e.symm).elim
  have w := Fintype.card_le_of_injective z inj
  simp at w

/-- The first accepted even number is at most 14. If there is none,
the blank run always has a defined successor. -/
theorem blank_choice :
    (∃ r, r<7 ∧ c.passes (2*r+2) ∧ (∀ i, i<r → ¬c.passes (2*i+2)) ∧
      run (board f) (blank 5) (2*r^2+24*r+32)=some (pair 14 (2*r+2) 2)) ∨
    ((∀ i, ¬c.passes (2*i+2)) ∧ ∀ j, run (board f) (blank 5) j≠none) := by
  classical
  by_cases yes : ∃ r, c.passes (2*r+2)
  · let r := Nat.find yes
    have y : c.passes (2*r+2) := Nat.find_spec yes
    have h : ∀ i, i<r → ¬c.passes (2*i+2) := fun i l => Nat.find_min yes l
    exact .inl ⟨r,c.probes r y h,y,h,c.launch_even r h y⟩
  push Not at yes
  refine .inr ⟨yes,?_⟩
  intro j stop
  have v := c.through j (fun i _ => yes i)
  have low : j ≤ 6+2*j*(j+8) := by nlinarith
  obtain ⟨s,e⟩ := Nat.exists_eq_add_of_le low
  rw [e,run_add,stop] at v
  contradiction

end Clock

theorem Routed.same_time (hf : Routed f) (hg : Routed g)
    (agree : ∀ i, 2 ≤ i → i+2 ≤ n → (hf.clock.passes i ↔ hg.clock.passes i)) :
    run (board f) (blank 5) t=some (output 17 n) ↔
    run (board g) (blank 5) t=some (output 17 n) :=
  hf.clock.blank_transfer hg.clock agree

end Goldbach18.Port56
#print axioms Goldbach18.Port56.Routed.start_iff
#print axioms Goldbach18.Port56.Clock.blank_choice
#print axioms Goldbach18.Port56.Routed.same_time
