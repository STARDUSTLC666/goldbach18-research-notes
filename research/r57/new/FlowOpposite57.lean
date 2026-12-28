import FlowFrontier57
set_option autoImplicit false
set_option maxHeartbeats 6400000
namespace New18.Room.Flow57
open Head Rotor34 Flow41 Orbit31 Flow54 Flow55 Flow56 Finset
variable {i j k t u a b n m r s p q L x T : ℕ}


noncomputable def traps (k T n : ℕ) : Finset ℕ := by
  classical
  exact (range (Flow54.start k)).filter fun t => t+n<Flow54.start k ∧
    ∃ u, Flow54.start k ≤ u ∧ u+n<T ∧ Barrier k t u n

def targets (x : ℕ) := Icc 1 x ×ˢ Ico x (2*x)
def level (k i b : ℕ) := k-b-3*i
def testLength (k x : ℕ) := k+2*x+4

theorem geometry (e : 8*x ≤ k) (d : (i,b)∈targets x) :
    1 ≤ i ∧ i ≤ x ∧ x ≤ b ∧ b < 2*x ∧ 0 < level k i b ∧
    level k i b+2*b+4 ≤ testLength k x ∧
    testLength k x ≤ (wave (level k i b) (2*b)).length ∧
    testLength k x ≤ k^2/2 ∧ k^2/2 ≤ spanTime (level k i b) (2*b) := by
  obtain ⟨i1,i2⟩ := mem_Icc.mp (mem_product.mp d).1
  obtain ⟨b1,b2⟩ := mem_Ico.mp (mem_product.mp d).2
  have a : 3*k ≤ 8*level k i b := by unfold level;omega
  have y : 3*k ≤ 2*pace (level k i b) (2*b) := by unfold pace level;omega
  have c : 9*k^2 ≤ 16*spanTime (level k i b) (2*b) := by
    unfold spanTime
    nlinarith only [Nat.mul_le_mul a y]
  have f : 8*k ≤ k^2 := by nlinarith only [show 8 ≤ k by omega]
  rw [wave_size]
  unfold testLength level at *
  omega

theorem obstacle (z : short T) (c : pos T=k) (e : 8*x ≤ k) (d : (i,b)∈targets x)
    (l : testLength k x ≤ n) (h : n ≤ k^2/2) :
    ∃ t∈traps k T n, word (t+(n-testLength k x)) (testLength k x)=
      branch (level k i b) (2*b) (testLength k x) := by
  classical
  obtain ⟨i1,i2,b1,b2,p,_,m,_,a⟩ := geometry e d
  have y := (short_iff _).mp z
  have f := Flow54.forced y (by decide) c
  have g := Flow54.unique_echo y (Flow54.simultaneous f (by decide : 0 < 1) (by omega)).1 (by decide)
  let s := level k i b
  let r := k-2*i
  let j := k-3*i
  have hr : 0 < r ∧ r<k := by unfold r;omega
  have hj : 1 < j ∧ j<k := by unfold j;omega
  have u := diagonal (f.1.mono hr.2.le) hr.1
  have v := failed f (show 0 < j by omega) hj.2.le
  obtain ⟨W,w⟩ := records p (2*b)
  obtain ⟨t,_,q,old⟩ := w r r (2*i) k u (by unfold level r;omega)
    (by omega) (by unfold r;omega)
  obtain ⟨t',l',q',late⟩ := w k j 0 k v (by unfold level j;omega) (by omega) (by omega)
  have o := records_barrier old late (by omega) p
  have t0 : Flow54.start (r+1) ≤ Flow54.start k := Flow44.time_le hr.2
  have t1 : Flow54.start k ≤ later k j := by unfold Flow54.start later atRow;omega
  have t2 := u.stops
  have t3 := ordered (show 0<1 by decide) hj.1 hj.2.le
  let N := spanTime s (2*b)
  have hn : n≤N := h.trans a
  refine ⟨t+(N-n),mem_filter.mpr ⟨mem_range.mpr ?_,?_,t'+(N-n),?_,?_,o.drop hn⟩,?_⟩
  · unfold N s;omega
  · unfold N s;omega
  · omega
  · unfold N s;omega
  rw [Nat.add_assoc,show N-n+(n-testLength k x)=N-testLength k x by omega]
  exact end_word old.seen m

end New18.Room.Flow57
#print axioms New18.Room.Flow57.geometry
#print axioms New18.Room.Flow57.obstacle
