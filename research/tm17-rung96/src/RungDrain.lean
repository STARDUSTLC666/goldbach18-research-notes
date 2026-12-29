import RungRow
/-! At a left number of one the two fields merge. For an even
row, the merged number is composite and the next outside visit halts. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
namespace TM17.Rung
open Split (mark testTime)
variable {p q n : ℕ}

theorem drain (q : ℕ) (l r : Bits) :
    Go table (q+7) (pair 1 q l r) (trial (q+3) l (false::r)) := by
  let u := true::true::false::l
  let v := false::false::r
  have a : Go table 7 (pair 1 q l r) (R 1 (false::false::u) (one q v)) := rfl
  have b := Go.sweepR (show act table 1 true=some (false,true,1) from rfl)
    q (false::false::u) v
  rw [rep_push,rep_push] at b
  exact (a.plus b).time (by omega)

def stop (n : ℕ) (l r : Bits) :=
  L (k:=17) 9 (false::l) (true::field n (false::r))
theorem dead (n : ℕ) (l r : Bits) :
    step table (view (stop n l r))=none := rfl

def endCost (q : ℕ) :=
  q+7+testTime (q+3)+(mark (q+3)+4+(q+3))+1

theorem terminal (bad : ¬(q+3).Prime) (l r : Bits) :
    Go table (endCost q) (pair 1 q (false::l) r) (stop (q+3) l r) := by
  obtain ⟨ha,le⟩ := positive (by omega) bad
  have g := ((drain q (false::l) r).plus
    (test (n:=q+3) (by omega) (false::l) (false::r)).2).plus
      (outside ha le (false::l) r)
  exact g.plus (show Go table 1 (L 15 (false::false::l) (field (q+3) (false::r)))
    (stop (q+3) l r) from rfl)

end TM17.Rung
#print axioms TM17.Rung.terminal
