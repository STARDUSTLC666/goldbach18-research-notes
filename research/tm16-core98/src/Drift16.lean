import PivotPath16
/-! The short example cannot be submitted as a solution. -/
namespace TM16.Pivot.Short
open ZeroStart

theorem drift (s : S) (w : Bool) (cmd : program s false = some (w,true,s))
    (l : Bits) (n : Nat) : ¬ Stops (tick program) ⟨s,l,[]⟩ n := by
  induction n generalizing l with
  | zero =>
    rintro ⟨z,run,halt⟩
    have eq : z = ⟨s,l,[]⟩ := (Option.some.inj run).symm
    rw [eq] at halt
    simp [tick,front,cmd] at halt
  | succ n ih =>
    have way : iter (tick program) ⟨s,l,[]⟩ 1 = some ⟨s,w::l,[]⟩ := by
      change tick program _ = _
      simp [tick,front,cmd,swing]
    intro h
    exact ih (w::l) (stop_split way h).2

theorem blank (n : Nat) :
    ¬ Stops (tick program) (seed (0 : S)) n := by
  have boot : iter (tick program) (seed (0 : S)) 2 = some ⟨11,[false,false],[]⟩ := rfl
  intro h
  exact drift 11 true rfl _ _ (stop_split boot h).2

theorem afterBoth (p k : Nat) (lp : Nat.Prime (p+2)) (rp : Nat.Prime (k+2))
    (l : Bits) (n : Nat) : ¬ Stops (tick program) (point (p+2) (k+2) l []) n := by
  obtain ⟨t,path⟩ := both p k lp rp l []
  have tail : iter (tick program)
      ⟨15,false::false::false::block (k+1) (block (p+1) (false::l)),[]⟩ 5 =
      some ⟨3,false::false::false::false::block (k+1) (block (p+1) (false::l)),[]⟩ := by
    rfl
  intro h
  exact drift 3 false rfl _ _ (stop_split (followed path tail) h).2

end TM16.Pivot.Short
#print axioms TM16.Pivot.Short.blank
#print axioms TM16.Pivot.Short.afterBoth
