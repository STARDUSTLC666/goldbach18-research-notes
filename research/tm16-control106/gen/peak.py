from core import *
# Force the fresh frontier A C M G H I B K D (O P) E J O P N.
# D1 is the only backward instruction. The two rereads fix K1 and D1.
polarity=38409
motion=allmask^(1<<7)
last={}
head=0
marks=[]
writes={}
for j in slots:
    b=(polarity>>(j//2)&1) ^ (j%2)
    if head in last:
        assert writes.setdefault(last[head],b)==b
    elif b:
        marks.append(head)
    last[head]=j
    head+=1 if motion>>j&1 else -1
assert min(last)==0 and max(last)==1423 and len(marks)==817 and writes=={21:0,7:1}
s="""import Frame106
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

def seedBits : ℕ := SEED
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
""".replace("SEED",str(sum(1<<i for i in marks)))
(dest/'Peak106.lean').write_bytes(s.encode())
