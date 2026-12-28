import Window77
/-!
A restricted inter-row transition for seven fillings of Q0. Based on
the counter stepping and Q0 prefixes from the R76 Wheel proofs.
-/
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 9000
namespace TM17.Recover.Flex
open Split (counter)

def Seven (slot : Slot) : Prop :=
  slot = some (false,true,4) ∨ slot = some (false,true,12) ∨
  slot = some (false,true,13) ∨ slot = some (true,false,6) ∨
  slot = some (true,false,9) ∨ slot = some (true,false,10) ∨
  slot = some (true,true,15)

variable {slot : Slot} (l r : Bits) {p q a b : ℕ}

theorem prefixStep (h : Seven slot) (p m : ℕ) :
    Run1 (table slot) (report p (m+2) l (false::false::r))
      (counter 0 1 4 m (pre p l) r) := by
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨34,by decide,rfl⟩
  · exact ⟨34,by decide,rfl⟩
  · exact ⟨36,by decide,rfl⟩
  · exact ⟨32,by decide,rfl⟩
  · exact ⟨42,by decide,rfl⟩
  · exact ⟨38,by decide,rfl⟩
  · exact ⟨38,by decide,rfl⟩

theorem advance (slot : Slot) (s t : ℕ) (h : t%2=1) :
    Run (table slot) (counter 0 1 s t l r) (counter 1 0 (s+t) 0 l r) := by
  induction t using Nat.strong_induction_on generalizing s with
  | ind t ih =>
    by_cases z : t=1
    · subst t; exact Run.ofGo (increment slot 0 0 s 0 l r)
    obtain ⟨a,rfl⟩ : ∃ a, t=a+2 := ⟨t-2,by omega⟩
    have g := (increment slot 0 0 s (a+1) l r).plus (wrap slot 1 (s+1) a l r)
    rw [show s+(a+2)=s+1+1+a by omega]
    exact (Run.ofGo g).trans (ih a (by omega) (s+1+1) (by omega))

theorem bridge (h : Seven slot) (hp : 4≤p) (hq : 3≤q) (odd : q%2=1) :
    Run1 (table slot) (report p q l (false::false::r))
      (entry (p-2) 1 (q+5) l r) := by
  obtain ⟨m,rfl⟩ : ∃ m, q=m+2 := ⟨q-2,by omega⟩
  have g := prefixStep l r h p m
  have x := advance (pre p l) r slot 4 m (by omega)
  have y := found slot 1 (4+m) (pre p l) r
  rw [show 1+(4+m)+1=m+2+4 by omega] at y
  have ret := back slot (by decide : 1≤1) (by omega : 1+1≤m+2+4) (pre p l) r
  have z := (y.plus ret).plus (older slot hp _ l r)
  exact g.trans_run (x.trans (Run.ofGo z))

end TM17.Recover.Flex
#print axioms TM17.Recover.Flex.prefixStep
#print axioms TM17.Recover.Flex.bridge

