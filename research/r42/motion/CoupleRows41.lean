import CoupleMirror41
/-! All mirrored windows coexist on one real trajectory. Apart from
their head position, neither scan has changed any tape cell when the
two D actions, with opposite directions, are about to occur. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace New18.Room.Flow41
open Head Rotor34
variable {k p q a b i : ℕ}

lemma Twin.repaired (s : Twin k p q a b) (z : ℤ) :
    square (a+lag q) z=square a z ∧ square (b+lag q) z=square b z := by
  have w (j : ℤ) : square (a+lag q) j=square a j := by
    have v := s.left.follow (blocked_left s.enough s.reject p).1
    rw [s.left.pair_tape,square,v.bit,show j-((k:ℤ)+ -2)=j-k+2 by omega,reset_cell]
  have c := (s.aligned le_rfl).changes (z-((p:ℤ)+2))
  rw [sub_add_cancel] at c
  exact ⟨w z,c.mp (w _)⟩

lemma row_earlier (s : p≤q) : atRow k q≤atRow k p := by
  unfold atRow
  apply Nat.add_le_add_left
  apply Finset.sum_le_sum_of_subset
  intro r h
  obtain ⟨a,b⟩ := Finset.mem_Ioc.mp h
  exact Finset.mem_Ioc.mpr ⟨by omega,b⟩

lemma row_ends (h : Broken k) (e : p+q=2*k+4) (hp : 2≤p) (hq : 2≤q) :
    atRow k (p-1)=atRow k p+delay p q+(2*p+10) := by
  rw [row_next e hp hq,ending _ _ (missed h e hp hq),Nat.add_assoc]

def late (k p : ℕ) := atRow k p+gate p

theorem twins (h : Broken k) (e : p+q=2*k+4) (hp : 2≤p) (u : p<q) (f : Free p) :
    Twin k p q (atRow k q) (late k p) ∧
    atRow k q+lag q+(2*q+10)=atRow k (q-1) ∧
    atRow k (q-1)≤atRow k p ∧ atRow k p<late k p ∧
    late k p+lag q+(3*p+12)=atRow k (p-1) := by
  have y : 2≤q := by omega
  have r : ¬Free q := fun z => missed h e hp y ⟨f,z⟩
  have v := entered h e (by omega) y
  have z := entered h (show q+p=2*k+4 by omega) (by omega) hp
  refine ⟨⟨z,(v.second hp f).1,r,y⟩,?_,row_earlier (by omega),by unfold late gate;omega,?_⟩
  · rw [row_ends h (by omega : q+p=2*k+4) y hp,delay,
      ite_eq_right (show ¬Contact36.cut q=0 from r)]
  rw [row_ends h e hp y,delay,ite_eq_left (show Contact36.cut p=0 from f),late]
  omega

theorem earliest_difference (s : Twin k p q a b) :
    (∀ j<lag q, visit (a+j)=visit (b+j)) ∧
    visit (a+lag q)≠visit (b+lag q) ∧
    (∀ j≤lag q, (run step blank (a+j)).s=(run step blank (b+j)).s) ∧
    (run step blank (a+lag q+1)).s≠(run step blank (b+lag q+1)).s := by
  obtain ⟨x,y,_,_,e,f⟩ := s.fork
  refine ⟨fun _ l => (s.synchronized l).1,by rw [x,y];decide,?_,by rw [e,f];decide⟩
  intro j h
  have c := (s.aligned h).state
  rw [full_run,full_run] at c
  exact c

end New18.Room.Flow41
#print axioms New18.Room.Flow41.Twin.repaired
#print axioms New18.Room.Flow41.twins
#print axioms New18.Room.Flow41.earliest_difference
