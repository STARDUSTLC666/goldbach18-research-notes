import HalfMin
/-! Two changes suffice. On a nonterminal even data value the two
rightmost test instructions now produce an exact two-cycle. -/
set_option autoImplicit false
namespace TM103.Half
open ZeroStart TM16.Nine TM16.Port

def power : Rules U
  | 7,true => some (true,true,2)
  | 2,true => some (true,false,7)
  | q,b => binary q b

theorem base : Bare power mark tint := by constructor <;> rfl

def sample (n : ℕ) (r : Bits) := view (probe mark tint (n+2) [] r)

theorem realInput (n : ℕ) (r : Bits) : sample n r = view (input n [] r) := by
  unfold sample
  rw [←entry]
  simpa [input,pad,List.replicate_succ] using
    erase (0:U) (List.replicate (n+1) true) (false::r) 3

theorem stopOne (r : Bits) : Stops (step power) (sample 0 r) 8 := by
  unfold sample
  exact ⟨view (σ:=U) ⟨2,[true,false,true,false],false::r⟩,by rw [carry];rfl,rfl⟩

theorem halfLen (j : ℕ) (r : Bits) :
    iter (step power) (sample (2*j+1) r) (Oclock (j+1)+2) =
      some (sample j (frame true j r)) := by
  have h : Go power (Oclock (j+1)+2) (probe mark tint (2*j+1+2) [] r)
      (input j [false,false] (frame true j r)) := by
    rw [show 2*j+1+2=2*(j+1)+1 by omega]
    apply (oddTime base (j+1) (by omega) [] r).chain
    unfold oddEnd input frame trail
    change Go power 2 ⟨9,pad true (j+1) [false,false],false::pad true (j+1) (false::r)⟩ _
    rw [pad_s true j,pad_s true j (false::r)]
    rfl
  rw [realInput j]
  unfold sample
  unfold Go at h
  rw [carry,h,Option.map_some]
  apply congrArg some
  simpa [input,pad,List.replicate_succ] using
    erase (0:U) (List.replicate (j+1) true) (false::frame true j r) 2

theorem trap (j : ℕ) (r : Bits) :
    ∃ y, iter (step power) (sample (2*(j+1)) r) (Eclock (j+2)) = some y ∧
      iter (step power) y 2 = some y := by
  refine ⟨view (evenEnd mark tint (j+2) [] r),?_,?_⟩
  · unfold sample
    rw [show 2*(j+1)+2=2*(j+2) by omega,carry]
    have h := evenTime base (j+2) (by omega) [] r
    unfold Go at h
    rw [h];rfl
  · rw [carry]
    unfold evenEnd atK trail
    rw [show j+2-1=j+1 by omega]
    change (iter (tick power) ⟨7,_,true :: pad true (j+1) (false::r)⟩ 2).map view =
      some (view ⟨7,_,true :: pad true (j+1) (false::r)⟩)
    rw [pad_s]
    rfl

theorem stuck {α : Type} {f : α → Option α} {x : α}
    (two : iter f x 2 = some x) (t : ℕ) : ¬ Stops f x t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro halt
    obtain ⟨le,a⟩ := stop_split two halt
    exact ih (t-2) (by omega) a

theorem noOdd (j : ℕ) (r : Bits) (t : ℕ) : ¬ Stops (step power) (sample (2*(j+1)) r) t := by
  obtain ⟨_,g,l⟩ := trap j r
  exact fun h => stuck l _ (stop_split g h).2

end TM103.Half
#print axioms TM103.Half.halfLen
#print axioms TM103.Half.noOdd
