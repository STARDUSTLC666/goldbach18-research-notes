import LongRows
import LongBits
import PrimeLists
/-! A concrete refutation for this table under the public timed specification.
It neither asserts the full Goldbach conjecture nor rules out other tables. -/
set_option autoImplicit false
namespace TM17.Long.Checked
open TM17.Bits

theorem machineInterval {n : ℕ} (lo : 4≤n) (hi : n≤37283398) (even : n%2=0) :
    Rows.Has n := by
  obtain ⟨p,q,a,b,e⟩ :=
    cutoff_of_tables ds_covers ps_ok mini_covers mid_ok tiny_ok n lo hi even
  exact ⟨p,q,a,b,e.symm⟩

theorem noWitnessAtHalt :
    Rows.HaltAt table (blank 0) 18641697 ∧
    ¬∃ n, Rows.Bad n ∧ n≤2*18641697+4 := by
  refine ⟨(exactHalt 18641697).mpr rfl,?_⟩
  rintro ⟨n,h,le⟩
  obtain ⟨l,e,bad⟩ := (Rows.badIff n).mp h
  exact bad (machineInterval l le e)

theorem long17Refuted : ¬Rows.BlankSpec table 0 :=
  refuteFromInterval fun _ l u e => machineInterval l u e

end TM17.Long.Checked
#print axioms TM17.Long.Checked.machineInterval
#print axioms TM17.Long.Checked.noWitnessAtHalt
#print axioms TM17.Long.Checked.long17Refuted
