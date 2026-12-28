import Tail77
/-! Positive and negative results for the seven fillings of Q0. -/
set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace TM17.Recover.Flex
variable {slot : Slot} (l r : Bits) {p q : ℕ}

theorem crossHit (h : Seven slot) (hp : p.Prime) (lo : 5≤p)
    (hq : 3≤q) (odd : q%2=1) (pair : TailPair (p-2) (p+q+4)) :
    Found slot l r (p+q+4) (report p q l (zero 4 r)) := by
  have step := bridge l (false::false::r) h (by omega : 4≤p) hq odd
  obtain ⟨i,j,a,b,e,t⟩ := passTail slot l r hp lo hq odd pair
  exact ⟨i,j,a,b,e,step.run.trans_run1 t⟩

theorem swapHit (h : Seven slot) (hp : p.Prime) (hq : 3≤q) (odd : q%2=1)
    (space : q+6≤p) (prime : (q+4).Prime) (breaks : ¬(q+6).Prime) :
    Found slot l r (p+q+4) (report p q l (zero 4 r)) := by
  exact crossHit l r h hp (by omega) hq odd
    ⟨q+4,p,prime,hp,by omega,by omega,breaks⟩

theorem fromThree (h : Seven slot) (hp : p.Prime) (space : 11≤p) :
    Found slot l r (p+7) (report p 3 l (zero 4 r)) :=
  swapHit l r h hp (q:=3) (by decide) (by decide) (by omega) (by decide) (by decide)

theorem crossMiss (h : Seven slot) (hp : p.Prime) (lo : 5≤p)
    (hq : 3≤q) (odd : q%2=1) (miss : ¬TailPair (p-2) (p+q+4)) :
    Failed slot (report p q l (zero 2 r)) := by
  have step := bridge l r h (by omega : 4≤p) hq odd
  obtain ⟨x,t,s,b⟩ := failTail slot l r hp lo miss
  exact ⟨x,step.run.trans t,s,b⟩

theorem falseAtFourteen (h : Seven slot) :
    Protected 14 ∧ ¬TailPair 5 14 ∧ Failed slot (report 7 3 l (zero 2 r)) := by
  have no : ¬TailPair 5 14 := by
    rintro ⟨a,b,pa,pb,eq,le,safe⟩
    have := pa.two_le
    have := pa.eq_two_or_odd
    rcases show a=2 ∨ a=3 ∨ a=5 by omega with e|e|e
    · rw [show b=12 by omega] at pb
      exact (by decide : ¬Nat.Prime 12) pb
    · rw [e] at safe; exact safe (by decide)
    · rw [e] at safe; exact safe (by decide)
  exact ⟨⟨7,7,by decide,by decide,rfl,.inl (by decide)⟩,no,
    crossMiss l r h (p:=7) (q:=3) (by decide) (by decide) (by decide) (by decide) no⟩

theorem stopThree (h : Seven slot) (hq : 3≤q) (odd : q%2=1) :
    Failed slot (report 3 q l (zero 2 r)) := by
  obtain ⟨m,rfl⟩ : ∃ m,q=m+2 := ⟨q-2,by omega⟩
  have g := prefixStep l r h 3 m
  have x := advance (pre 3 l) r slot 4 m (by omega)
  have y := found slot 1 (4+m) (pre 3 l) r
  have ret := back slot (by decide : 1≤1) (by omega : 1+1≤1+(4+m)+1) (pre 3 l) r
  obtain ⟨z,t,s,b⟩ := finalThree slot l r (1+(4+m)+1)
  exact ⟨z,((g.run.trans x).trans (Run.ofGo (y.plus ret))).trans t,s,b⟩

end TM17.Recover.Flex
#print axioms TM17.Recover.Flex.crossHit
#print axioms TM17.Recover.Flex.swapHit
#print axioms TM17.Recover.Flex.fromThree
#print axioms TM17.Recover.Flex.crossMiss
#print axioms TM17.Recover.Flex.falseAtFourteen
#print axioms TM17.Recover.Flex.stopThree

