import FlowEarly58
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000
namespace New18.Room.Flow58
open Head Rotor34 Flow41 Orbit31 Control Contact36
variable {i j k t u a b n m s p q : ℕ} {X Y Z : Conf} {c d e f l h : ℤ}


theorem exact_phase (v : Reached t (pair p q) c) (hp : 2≤p) (hq : 2≤q)
    (d : ¬Flow40.tests p q) :
    ∃ i, t ≤ i ∧ i+5=t+Flow40.ticks p q ∧ Flow41.square i (c-1)=false ∧
      Flow41.square (i+1) (c-1)=true ∧ Flow41.square (i+5) (c-1)=false := by
  obtain ⟨p,rfl⟩ : ∃ m,p=m+1 := ⟨p-1,by omega⟩
  have w := (v.follow (reset_box hp hq d)).follow (launchC p q)
  have y := core p q
  let i := t+Flow41.delay (p+1) q+2+(2*p+5)
  have g : Reached i (tailR p q) (c-1) := by
    refine ⟨by unfold i;rw [run_add,w.config,y.1],?_⟩
    unfold i
    rw [Span47.follow w,y.2.1];omega
  have m : mark i=(.R,false) := by rw [mark,g.config];rfl
  have u : i+5=t+Flow40.ticks (p+1) q := by
    rw [Flow41.ending _ _ d];unfold i;omega
  refine ⟨i,by unfold i;omega,u,?_,?_,?_⟩
  · rw [Flow41.square,←g.head,by_head,m]
  · rw [Flow41.square,by_write,ite_eq_left g.head.symm,m];rfl
  have a := v.follow (down_box hp hq d)
  rw [u,Flow41.square,a.bit,show c-1-(c+0)=(-1:ℤ) by omega]
  rfl

end New18.Room.Flow58
#print axioms New18.Room.Flow58.exact_phase
