import Frame106
/-! The same control transcript can coexist with a genuine blank
halt at exactly 15, when the observed run can use a dense tape. -/
set_option autoImplicit false
set_option maxRecDepth 110000
set_option maxHeartbeats 180000000
namespace R106.Flow
open ZeroStart Pair106
def peakTable : Machine := fun s b =>
  let j := 2*s.val+(b ^^ bit 38409 s.val).toNat
  if j=26 then none else some (j==7,j != 7,idx (target j-1))

def seedBits : ℕ := 42334689555110145164169811521665279373949361274917928911882324747359754297307857951817621392837057307875955960614355537927955672989352935229993502663398085708932341701911238123551094164016519325825710574562682334361818590460451802362748874288189071497133509027279886205027467892234539156594405365818393354347250240455201827388008513460089985425902049640517575049575121795915642951404287157854451765412184015750375142382304885887
def dense : R106.Bits := (List.range 1424).map (bit seedBits)

theorem attained : scan peakTable [] dense 0 1433=true := by decide +kernel

theorem peak : (∃ t : Control peakTable, t.tape 0=R106.cells [] dense) ∧
    Stops (Infer105.step peakTable) (0,Infer105.zero) 15 := by
  refine ⟨plays attained,?_⟩
  rw [←seedEq,stops]
  have a : ((iter (tick peakTable) (seed 0) 15).isSome=true ∧
      (iter (tick peakTable) (seed 0) (15+1)).isNone=true) := by decide +kernel
  rw [iter_add (tick peakTable) (seed 0) 15 1] at a
  cases g : iter (tick peakTable) (seed 0) 15 with
  | none => simp [g] at a
  | some z =>
    rw [g] at a
    exact ⟨z,g,Option.isNone_iff_eq_none.mp a.2⟩
end R106.Flow
#print axioms R106.Flow.peak
