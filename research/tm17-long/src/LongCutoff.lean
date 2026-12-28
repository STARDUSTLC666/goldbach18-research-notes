import LongRefuted
/-! The time bound applies to every proposed machine and every internal encoding.
The finite computation is used only on its proved interval. -/
set_option autoImplicit false
namespace TM17.Long.Checked

open TM17.Bits

/-- The last certified block still covers all even inputs below 6110². -/
theorem filterInterval {n : ℕ} (lo : 4≤n) (hi : n≤37332098) (ev : n%2=0) :
    Rows.Has n := by
  by_cases a : n≤37283398
  · exact machineInterval lo a ev
  let k := (n-37232640)/2
  have b : n=37230592+2048+2*k := by unfold k; omega
  have s : k<262144 := by unfold k; omega
  obtain ⟨p,q,hp,hq,sum⟩ := area_ok (by decide) (by omega) ds_covers ps_ok ok71 s
  exact ⟨p,q,hp,hq,(b.trans sum).symm⟩

theorem haltLowerBound {k : ℕ} {M : Machine k} {s : Fin k} {t : ℕ}
    (good : Rows.BlankSpec M s) (halt : Rows.HaltAt M (blank s) t) :
    18666048 ≤ t := by
  by_contra! h
  obtain ⟨n,b,le⟩ := good.2 t halt
  obtain ⟨lo,ev,bad⟩ := (Rows.badIff n).mp b
  exact bad (filterInterval lo (by omega) ev)

/-- Every compliant 17-state table can execute at least 18,666,048 steps.
This includes tables that never halt. -/
theorem livePrefix {k : ℕ} {M : Machine k} {s : Fin k} (good : Rows.BlankSpec M s)
    (t : ℕ) (bound : t≤18666048) : ∃ x, run M (blank s) t = some x := by
  induction t with
  | zero => exact ⟨_,rfl⟩
  | succ t ih =>
    obtain ⟨x,e⟩ := ih (by omega)
    change ∃ y, (run M (blank s) t).bind (step M)=some y
    rw [e]
    cases a : step M x with
    | some y => exact ⟨y,a⟩
    | none =>
      have h := haltLowerBound (t:=t) good ⟨x,e,a⟩
      omega

theorem filter17 (M : Machine 17) (ok : Rows.BlankSpec M 0) :
    ∃ c, run M (blank 0) 18666048 = some c := livePrefix ok _ le_rfl

end TM17.Long.Checked
#print axioms TM17.Long.Checked.filterInterval
#print axioms TM17.Long.Checked.haltLowerBound
#print axioms TM17.Long.Checked.livePrefix
#print axioms TM17.Long.Checked.filter17

