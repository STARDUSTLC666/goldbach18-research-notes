import FastMerge
/-! An obstruction independent of the time allowed for the ordinary rule. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000
namespace SesameDown.Speed

variable (j : Slot)

theorem jump : run (machine j) (pair 14 4 19) 106 = some (pair 14 5 22) := by
  have g : Go (original j) 106 (pairTape 14 4 19 [false,false,false] [])
      (pairTape 14 5 22 [false] []) := by rfl
  have z := iterate_sound g
  rw [view_pairTape (allZero_cons (allZero_cons (allZero_cons allZero_nil))) allZero_nil,
      view_pairTape (allZero_cons allZero_nil) allZero_nil] at z
  change run (relabel (original j)) (rename (pair 14 4 19)) _ = _
  rw [run_rename,z]
  rfl

/-- Two halting configurations reachable on one trajectory agree. -/
theorem terminal_eq {k : ℕ} {M : Machine k} {x y z : Config k}
    (a : reaches M x y) (b : reaches M x z)
    (hy : step M y = none) (hz : step M z = none) : y=z := by
  obtain ⟨t,_,h⟩ := a
  obtain ⟨u,_,g⟩ := b
  rcases lt_trichotomy t u with l|l|l
  · have f : run M x (t+1) = none := by
      change (run M x t).bind _ = _
      rw [h]
      exact hy
    rw [show u=t+1+(u-(t+1)) by omega,run_add,f] at g
    contradiction
  · rw [l,g] at h
    exact (Option.some.inj h).symm
  have f : run M x (u+1) = none := by
    change (run M x u).bind _ = _
    rw [g]
    exact hz
  rw [show t=u+1+(t-(u+1)) by omega,run_add,f] at h
  contradiction

/-- The four shifts from (5,22) and the three from (4,19) are already
inconsistent for every setting of J0. -/
theorem no_shift : ¬ (∀ p q : ℕ, 2 ≤ p → 2 ≤ q → ¬(p.Prime ∧ q.Prime) →
    reaches (machine j) (pair 14 p q) (pair 14 (p-1) (q+1))) := by
  intro h
  have a : reaches (machine j) (pair 14 4 19) (output 2 23) :=
    (h 4 19 (by decide) (by decide) (by decide)).trans
      ((h 3 20 (by decide) (by decide) (by decide)).trans
      ((h 2 21 (by decide) (by decide) (by decide)).trans ⟨2,by decide,unit j 22⟩))
  have b : reaches (machine j) (pair 14 5 22) (output 2 27) :=
    (h 5 22 (by decide) (by decide) (by decide)).trans
      ((h 4 23 (by decide) (by decide) (by decide)).trans
      ((h 3 24 (by decide) (by decide) (by decide)).trans
      ((h 2 25 (by decide) (by decide) (by decide)).trans ⟨2,by decide,unit j 26⟩)))
  have z : reaches (machine j) (pair 14 4 19) (pair 14 5 22) := ⟨106,by decide,jump j⟩
  have eq := terminal_eq a (z.trans b) (halted j _) (halted j _)
  have bad := congrArg (fun x : Config 18 => x.2 27) eq
  change false=true at bad
  contradiction

end SesameDown.Speed
#print axioms SesameDown.Speed.jump
#print axioms SesameDown.Speed.no_shift
