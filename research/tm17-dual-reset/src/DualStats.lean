import DualBarrier
/-! The two independent indices below enumerate each control exactly once. -/
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 64000
namespace TM17.Dual.Reset

def decode (n : ℕ) : Slot :=
  if n=0 then none else
  some (decide (35≤n),decide (17≤(n-1)%34),⟨(n-1)%17,Nat.mod_lt _ (by decide)⟩)

theorem leftInv (s : Slot) : decode (index s)=s ∧ index s<69 := by
  rcases s with _|⟨w,d,⟨i,h⟩⟩
  · decide
  have all : ∀ (u v : Bool) (k : Fin 17), decode (index (some (u,v,k))) = some (u,v,k) ∧
      index (some (u,v,k)) < 69 := by decide +kernel
  exact all w d ⟨i,h⟩

theorem rightInv : ∀ i : Fin 69, index (decode i.val)=i.val := by decide +kernel

theorem indexed (i j : Fin 69) (t : ℕ) :
    Rows.HaltAt (table (decode i.val,decode j.val)) (signal 7 5) t ↔
      lookup i.val j.val = some t := by
  rw [exactClock]
  unfold clock
  rw [rightInv i,rightInv j]

def grid : List (Option ℕ) :=
  (List.range 69).flatMap fun i => (List.range 69).map (lookup i)

theorem totals : grid.length=4761 ∧ grid.countP Option.isSome=1675 ∧
    grid.countP Option.isNone=3086 := by decide +kernel

def late : List ℕ := grid.filterMap fun v => v.filter (fun t => 20000<t)
theorem delays : late = [170522,38774,38774,38786,38798,38762] := by decide +kernel

end TM17.Dual.Reset
#print axioms TM17.Dual.Reset.indexed
#print axioms TM17.Dual.Reset.totals
#print axioms TM17.Dual.Reset.delays
