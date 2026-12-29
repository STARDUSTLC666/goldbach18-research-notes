import Prefix203

/-!
Five binary tests distinguish the 24 representatives even up to control
renaming. Each test follows two instruction paths on supplied symbols
and compares their destinations. A missing instruction leaves the
control unchanged in this graph invariant only.
-/
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 5000
namespace TM17.Prefix203

def edge (M : Machine 16) (s : Fin 16) (b : Bool) :=
  ((act M s b).map (fun t => t.2.2)).getD s

def walk (M : Machine 16) (s : Fin 16) : Bits → Fin 16
  | [] => s
  | b::w => walk M (edge M s b) w

def probe (M : Machine 16) (s : Fin 16) (u v : Bits) :=
  walk M s u == walk M s v

private abbrev o := false
private abbrev x := true

def signature (M : Machine 16) (s : Fin 16) :=
  (probe M s [] [o,x],
   probe M s [] [x,o,o,x,o,x,o,o],
   probe M s [x,o,o,o,o,o] [x,o,o,o,o,x,x,o,x],
   probe M s [x,o,o,x] [x,o,o,x,o,o,o,o],
   probe M s [x,o,o,o,o,x,x] [x,o,o,x,o,o,x])

def code (i : Fin 24) :=
  let b := i.val % 12
  (decide (2 ≤ b ∧ b < 8),
   decide (i.val < 12),
   i.val % 2 == 1,
   decide (b < 6 ∨ (8 ≤ b ∧ b < 10)),
   decide ((2 ≤ b ∧ b < 4) ∨ (8 ≤ b ∧ b < 10)))

theorem known : ∀ i : Fin 24, signature (machine i) 6 = code i := by decide +kernel

theorem unique : ∀ i j : Fin 24, code i = code j → i=j := by decide +kernel

/-- Even a renaming that preserves only the completed transition graph
and start state cannot identify distinct entries of the list. -/
theorem distinct {i j : Fin 24} (f : Fin 16 → Fin 16)
    (inj : Function.Injective f) (start : f 6 = 6)
    (h : ∀ s b, f (edge (machine i) s b) = edge (machine j) (f s) b) : i = j := by
  have path (w : Bits) (s : Fin 16) :
      f (walk (machine i) s w) = walk (machine j) (f s) w := by
    induction w generalizing s with
    | nil => rfl
    | cons b w ih => rw [walk,walk,ih,h]
  have test (u v : Bits) : probe (machine i) 6 u v = probe (machine j) 6 u v := by
    apply Bool.eq_iff_iff.mpr
    rw [probe,probe,beq_iff_eq,beq_iff_eq,←inj.eq_iff,path,path,start]
  apply unique
  rw [← known,← known]
  simp only [signature,test]

end TM17.Prefix203
#print axioms TM17.Prefix203.distinct
