import LiftRigid
/-! Sharpness of the length 119. Delete M1 only. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384
namespace TM17.Lift

def cut : Machine 17 := fun s => if s=12 then ((board s).1,none) else board s

theorem cutEnds : run cut (blank 0) 119=none := by
  have test : (iterate cut (vacant 0) 118).isSome=true := by decide +kernel
  obtain ⟨z,g⟩ := Option.isSome_iff_exists.mp test
  have dead : iterate cut (vacant 0) 119=none := by decide +kernel
  change (iterate cut (vacant 0) 118).bind (finiteStep cut)=none at dead
  rw [g,Option.bind_some] at dead
  have st : act cut z.s z.here=none := Option.map_eq_none_iff.mp dead
  have r := iterate_sound g
  rw [view_vacant] at r
  change (run cut (blank 0) 118).bind (step cut)=none
  rw [r,Option.bind_some]
  change (act cut z.s z.here).map (post (view z))=none
  rw [st];rfl

theorem cutAgrees (i : ℕ) (lt : i≤118) :
    run board (blank 0) i=run cut (blank 0) i := by
  have test : (iterate cut (vacant 0) 118).isSome=true := by decide +kernel
  obtain ⟨z,g⟩ := Option.isSome_iff_exists.mp test
  have r := iterate_sound g
  rw [view_vacant] at r
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [show 118=i+1+(118-(i+1)) by omega,run_add] at r
    obtain ⟨y,hy,_⟩ := Option.bind_eq_some_iff.mp r
    change (run cut (blank 0) i).bind (step cut)=some y at hy
    obtain ⟨c,hc,st⟩ := Option.bind_eq_some_iff.mp hy
    change (run board (blank 0) i).bind (step board)=(run cut (blank 0) i).bind (step cut)
    rw [ih (by omega),hc,Option.bind_some,Option.bind_some]
    by_cases e : c.1=12
    · cases b : c.2 0
      · simp [step,cut,e,b]
      · simp [step,cut,e,b] at st
    · simp [step,cut,e]

theorem sharp :
    (∀ i, i≤118 → run board (blank 0) i=run cut (blank 0) i) ∧
    run board (blank 0) 119≠run cut (blank 0) 119 := by
  obtain ⟨c,g⟩ := alive 119
  exact ⟨cutAgrees,by rw [g,cutEnds];exact Option.some_ne_none _⟩

end TM17.Lift
#print axioms TM17.Lift.sharp
