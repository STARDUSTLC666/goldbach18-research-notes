import C41Cases
namespace Goldbach18F12.Clean34.Low41
open Boot37 Blank40
variable {k : ℕ} {M : Machine k} {X Y z s t : Fin k} {a b r : Bool}
variable (c : Fresh12Clean M)

theorem pushL (g : act M s a = some (b,false,t)) (l r : Bits) (i : ℤ)
    (h : (box s l a r).2 i ≠ (Goal c).2 i) :
    Before c (box s l a r) (box t l.tail (l[0]?.getD false) (b :: r)) :=
  before_step c (iterate_sound (Go.stepL g l r)) i h

theorem pushR (g : act M s a = some (b,true,t)) (l r : Bits) (i : ℤ)
    (h : (box s l a r).2 i ≠ (Goal c).2 i) :
    Before c (box s l a r) (box t (b::l) (r[0]?.getD false) r.tail) :=
  before_step c (iterate_sound (Go.stepR g l r)) i h

variable (S : Setting c X Y z)
include S

theorem lost_all (o : Lost c (box c.qO [] false [])) (x : Lost c (box X [] false [])) :
    ¬ Boot37.Starts c := by
  rintro ⟨s,n,_,f⟩
  rw [←blank] at f
  rcases split_all c S s with g|rfl|rfl|rfl|rfl|rfl
  · exact inner_zero c g n f
  · exact o n f
  · exact ((right c c.cP0 [] [] 0 (by change false ≠ true;decide)).lost o) n f
  · exact x n f
  · exact stuck c (x:=box _ [] false []) S.dead rfl n f
  · exact stuck c (x:=box _ [] false []) S.leg.stop rfl n f

theorem lost_Y (u : act M X false = some (b,r,Y)) : Lost c (box X [] false []) := by
  cases r
  · apply (left c u [] [] 0 (by change false ≠ true;decide)).lost
    exact stuck c S.dead rfl
  · apply (right c u [] [] 0 (by change false ≠ true;decide)).lost
    exact stuck c S.dead rfl

omit S in
theorem lost_P (u : act M X false = some (true,false,c.qP)) : Lost c (box X [] false []) := by
  have t0 := left c u [] [] 0 (by change false ≠ true;decide)
  have t1 := right c c.cP0 [] [true] 0 (by change false ≠ true;decide)
  have t2 := right c c.cO1 [] [] 1 (by change false ≠ true;decide)
  exact ((t0.chain t1).chain t2).lost (ray c c.cL0 [true])

end Goldbach18F12.Clean34.Low41
#print axioms Goldbach18F12.Clean34.Low41.lost_all
