import ForkBlank41
/-! Undo all the apparent Q mergers using a local width read at the landing.
Both the time and the initial location of the merger sweep are recovered. -/
set_option autoImplicit false
set_option maxHeartbeats 640000
namespace New18.Room.Fork41
open Head Orbit31 Motion
variable {x y : FullConf} {m n t u i j : ℕ}

/-- Only a finite prefix of the positive half-tape is used to specify the length. -/
def Width (y : FullConf) (n : ℕ) :=
    6≤n ∧ bar y (2*n-5) ∧ y.2 ((2*n-4:ℕ):ℤ)=false

def Reach (x : FullConf) := ∃ u, run fullStep fullBlank u=x

theorem at_corner (a : Corner (run fullStep x t)) : firstLocked x (t+20) := by
  have h := (corner_end a).1
  rw [←run_add] at h
  exact (first_iff_portal _ (t+19)).mpr h.portal

theorem time_eq (a : Corner y) (b : run fullStep x i=y) (c : run fullStep x j=y) :
    i=j := by
  have e := lock_unique (at_corner (b.symm ▸ a : Corner (run fullStep x i)))
    (at_corner (c.symm ▸ a : Corner (run fullStep x j)))
  omega

theorem right_tail (h : Hit fullBlank t n) (j : ℕ) :
    (run fullStep fullBlank t).2 ((j:ℤ)+1)=true ↔ j<n-5 := by
  obtain ⟨_,_,r,_⟩ := reconstruct h
  rw [full_run,r]
  change cell _ ((j:ℤ)+1)=true ↔ j<n-5
  rw [cell_right]
  simp [halfRead,startD,w,List.getElem?_replicate]
  split <;> simp_all only [Option.getD_some,Option.getD_none,Bool.false_eq_true]

theorem full_width (h : Hit fullBlank t n) (j : ℕ) (p : 0<j) :
    (run fullStep fullBlank (t+n)).2 j=true ↔ j≤2*n-5 := by
  have l := (reconstruct h).1
  rw [run_add,(word_go h.2 h.1).1]
  by_cases e : j≤n
  · exact iff_of_true (h.2.2.1 j p e) (by omega)
  change (run fullStep fullBlank t).2 ((j:ℤ)-n)=true ↔ _
  rw [show (j:ℤ)-n=((j-n-1:ℕ):ℤ)+1 by omega,right_tail h]
  omega

theorem width_of (h : Hit fullBlank t n) : Width (run fullStep fullBlank (t+n)) n := by
  have l := (reconstruct h).1
  refine ⟨l,fun j p e => (full_width h j p).mpr e,?_⟩
  exact Bool.eq_false_iff.mpr (fun k => by
    have := (full_width h (2*n-4) (by omega)).mp k
    omega)

private lemma compare_width (h : Width y n) (g : Width y m) : m≤n := by
  obtain ⟨l,_,d⟩ := h
  by_contra! e
  have a := g.2.1 (2*n-4) (by omega) (by omega)
  rw [d] at a
  contradiction

theorem width_unique (h : Width y n) (g : Width y m) : n=m :=
  le_antisymm (compare_width g h) (compare_width h g)

/-- On blank history, six observed bits at Q impose a complete sweep and a
specific right run. In particular its length must be odd. -/
theorem prior_sweep (a : Corner y) (r : Reach y) :
    ∃ t n, Hit fullBlank t n ∧ run fullStep fullBlank (t+n)=y ∧
      Width y n ∧ drift fullBlank (t+n)=(n:ℤ)-1 := by
  obtain ⟨i,b⟩ := r
  have q := at_corner (b.symm ▸ a : Corner (run fullStep fullBlank i))
  obtain ⟨t,n,h,e⟩ := first_iff_hit.mp q
  rw [show i=t+n by omega] at b
  refine ⟨t,n,h,b,b ▸ width_of h,?_⟩
  rw [drift_join,west_move (word_go h.2 h.1).2,Mark33.blank_drift,(reconstruct h).2.1]
  omega

theorem before_D (h : Hit fullBlank t n) :
    ∃ u, t=u+1 ∧ (run fullStep fullBlank u).1=.K ∧
      (run fullStep fullBlank u).2 0=true ∧ dir (run fullStep fullBlank u)=true := by
  have e := h.2.1
  have b : (run fullStep fullBlank t).2 1=true := by
    have l := (reconstruct h).1
    exact (right_tail h 0).mpr (by omega)
  cases t with
  | zero => contradiction
  | succ u => exact ⟨u,rfl,fromD e b⟩

private theorem rewind (h : Hit fullBlank t n) (b : run fullStep fullBlank (t+n)=y)
    (l : m≤n) : run fullStep fullBlank (t+(n-m)) =
      back y m (if m=n then .D else .Q) := by
  have e := at_index h.2 (i:=n-m) (by omega)
  rw [←run_add,show n-(n-m)=m by omega] at e
  rw [run_add,(word_go h.2 h.1).1] at b
  rw [b] at e
  rw [e]
  by_cases d : m=n
  · simp [d]
  rw [ite_eq_right d,ite_eq_right (by omega : n-m≠0)]

/-- A complete answer for every depth up to the width-determined cutoff.
The left side imposes no direction restriction. -/
theorem past (a : Corner y) (r : Reach y) (w : Width y n) (l : m≤n) :
    Reach x ∧ run fullStep x m=y ↔ x=back y m (if m=n then .D else .Q) := by
  obtain ⟨t,n',h,b,v,_⟩ := prior_sweep a r
  have e := width_unique w v
  subst n'
  rw [← rewind h b l]
  constructor
  · rintro ⟨⟨u,rfl⟩,f⟩
    rw [←run_add] at f
    have c := time_eq a b f
    rw [show u=t+(n-m) by omega]
  rintro rfl
  refine ⟨⟨_,rfl⟩,?_⟩
  rw [←run_add,show t+(n-m)+m=t+n by omega,b]

/-- The part left of the equivalence includes all depths. The move before
the sweep is K going right. -/
theorem straight_past (a : Corner y) (r : Reach y) (w : Width y n) :
    Reach x ∧ run fullStep x m=y ∧ west x m ↔
      m≤n ∧ x=back y m (if m=n then .D else .Q) := by
  constructor
  · rintro ⟨⟨u,rfl⟩,e,g⟩
    obtain ⟨t,n',h,b,v,_⟩ := prior_sweep a r
    have c := width_unique w v
    subst n'
    have f := e
    rw [←run_add] at f
    have q := time_eq a b f
    have l : m≤n := by
      by_contra! z
      obtain ⟨j,jt,_,_,turn⟩ := before_D h
      have d := g (j-u) (by omega)
      rw [←run_add,show u+(j-u)=j by omega,turn] at d
      contradiction
    exact ⟨l,(past a r w l).mp ⟨⟨_,rfl⟩,e⟩⟩
  rintro ⟨l,e⟩
  obtain ⟨u,f⟩ := (past a r w l).mpr e
  refine ⟨u,f,?_⟩
  obtain ⟨t,n',h,b,v,_⟩ := prior_sweep a r
  have c := width_unique w v
  subst n'
  rw [e,←rewind h b l]
  intro j p
  rw [run_add,←run_add fullStep (run fullStep fullBlank t)]
  exact (word_go h.2 h.1).2 _ (by omega)

/-- Among the two predecessors of a Q sweep, only one can occur on the blank orbit.
This uses the six-cell test and the measured run length. -/
theorem prune (a : Corner y) (r : Reach y) (w : Width y n) (p : 0<m) (l : m≤n)
    (s : State) (v : s=.D ∨ s=.Q) :
    Reach (back y m s) ↔ s=(if m=n then .D else .Q) := by
  have q := w.1
  have d : bar y m := fun j h k => w.2.1 j h (by omega)
  have f : run fullStep (back y m s) m=y := by
    apply ((reverse_sweep a.1 p d).mpr ?_).1
    rcases v with rfl|rfl
    · exact .inl rfl
    exact .inr rfl
  constructor
  · intro g
    exact congrArg Prod.fst ((past a r w l).mp ⟨g,f⟩)
  intro e
  exact ((past a r w l).mpr (congrArg (back y m) e)).1
end New18.Room.Fork41
#print axioms New18.Room.Fork41.prior_sweep
#print axioms New18.Room.Fork41.before_D
#print axioms New18.Room.Fork41.past
#print axioms New18.Room.Fork41.straight_past
#print axioms New18.Room.Fork41.prune
