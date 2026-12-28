import Wire56
/-! Reading the seven free rows as a finite sequence of states. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Goldbach18.Wire56
open Port56 Port56Tail

def read (x : Raw) : Reader (plug x) 7 where
  code := names
  first := 0
  next := x.1
  take := fun i => decide (x.2 i=0)
  firstAt := rfl
  read i l r := Run.ofGo (Go.stepR
    (show act (board (plug x)) (names i) true = some (true,true,names (x.1 i))
      from congrArg Prod.snd (entry x i)) l r)
  finish i a l r := by
    have row : act (board (plug x)) (names i) false=off (x.2 i) :=
      congrArg Prod.fst (entry x i)
    simp only [decide_eq_true_eq]
    split
    · rename_i yes
      rw [yes] at row
      exact Run.ofGo (Go.stepR (show act (board (plug x)) (names i) false=some (false,true,14)
        from row) (one (a+3) (false::l)) r)
    rename_i no
    have finish (z : Fin 18) (s : act (board (plug x)) (names i) false=some (false,false,z))
        (u : act (board (plug x)) z true=some (true,false,2)) :
        Run (board (plug x)) (R (names i) (one (a+3) (false::l)) (false::r)) (bad a l r) := by
      have move0 := Go.stepL s (one (a+3) (false::l)) r
      have y := Go.stepL u (one (a+2) (false::l)) (false::r)
      have m := Go.sweepL (show act (board (plug x)) 2 true=some (true,false,2) from rfl)
        (a+2) (false::l) (true::false::r)
      rw [rep_push] at m
      have e := Go.stepL (show act (board (plug x)) 2 false=some (false,false,15) from rfl)
        l (one (a+3) (false::r))
      exact Run.ofGo (((move0.plus y).plus m).plus e)
    by_cases one : x.2 i = 1
    · rw [one] at row
      exact finish 2 row rfl
    rw [off,ite_eq_right no,ite_eq_right one] at row
    exact finish 15 row rfl

abbrev path (x : Raw) (n : ℕ) := (read x).slot n

theorem zero (x : Raw) : path x 0=0 := rfl
theorem step_eq (x : Raw) (i : ℕ) : path x (i+1)=x.1 (path x i) := rfl

theorem answers (x : Raw) : Nine (plug x) ↔
    ∀ i : Fin 8, (x.2 (path x i.val)=0 ↔ (i.val+2).Prime) := by
  have eq (q : ℕ) : (read x).language q ↔ x.2 (path x (q-2))=0 :=
    by change (decide (x.2 (path x (q-2))=0)=true ↔ _);simp
  constructor
  · intro h i
    have t := caught (read x) h (q:=i.val+2) (by omega) (by omega)
    rwa [eq,Nat.add_sub_cancel] at t
  intro h q lo hi
  rw [(read x).test.exact lo,eq,eq]
  have two := (h 0).mpr Nat.prime_two
  have m := h ⟨q-2,by omega⟩
  change x.2 (path x (q-2))=0 ↔ (q-2+2).Prime at m
  rw [Nat.sub_add_cancel lo] at m
  exact ⟨fun u => m.mp u.2,fun p => ⟨two,m.mpr p⟩⟩

end Goldbach18.Wire56
#print axioms Goldbach18.Wire56.answers
