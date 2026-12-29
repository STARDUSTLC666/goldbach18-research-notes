import OverlapFall
/-!
Full recurrence on the two-mark start is equivalent to failure
of the arithmetic row test. The light-cone and deterministic-orbit
lemmas adapt the R83 LadderGrowth proof.
-/
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace TM17.Overlap
variable {n t b : ℕ} {c d : Config 17}

def RepeatAt (t : ℕ) : Prop :=
  ∃ s c, s<t ∧ run board (view seed) s=some c ∧ run board (view seed) t=some c

def Fails (n : ℕ) : Prop := 6≤n ∧ 2∣n ∧ ready n=false

def First (n : ℕ) : Prop := Fails n ∧ ∀ m, m<n → ¬Fails m

theorem atStart {k : ℕ} (past : ∀ i, i<k → ready (6+2*i)=true) :
    run board (view seed) (80+blockTime 6 k)=some (view (row (6+2*k) [] [])) := by
  rw [run_add,iterate_sound boot]
  exact rows (by decide) (by decide) past []

theorem atFirst (first : First n) :
    ∃ u, run board (view seed) u=some (view (anchor n [] [])) ∧
       ∀ j, run board (view seed) (u+j*period n)=some (view (anchor n [] [])) := by
  obtain ⟨⟨hn,he,h⟩,past⟩ := first
  obtain ⟨k,rfl⟩ : ∃ k,n=6+2*k := ⟨(n-6)/2,by omega⟩
  have good : ∀ i, i<k → ready (6+2*i)=true := by
    intro i hi
    by_contra! bad
    exact past (6+2*i) (by omega) ⟨by omega,by omega,by simpa using bad⟩
  obtain ⟨t,g,loop⟩ := failCycle hn he h [] []
  have reach : run board (view seed) (80+blockTime 6 k+t) =
      some (view (anchor (6+2*k) [] [])) := by
    rw [run_add,atStart good]
    exact iterate_sound g
  refine ⟨_,reach,?_⟩
  intro j
  induction j with
  | zero => rw [Nat.zero_mul,Nat.add_zero];exact reach
  | succ j ih =>
    rw [Nat.succ_mul,←Nat.add_assoc,run_add,ih]
    exact iterate_sound loop

theorem least (fail : Fails n) : ∃ m, First m ∧ m≤n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases earlier : ∃ m, m<n ∧ Fails m
    · obtain ⟨m,lt,bad⟩ := earlier
      obtain ⟨k,fst,le⟩ := ih m lt bad
      exact ⟨k,fst,by omega⟩
    exact ⟨n,⟨fail,fun m lt bad => earlier ⟨m,lt,bad⟩⟩,le_rfl⟩

theorem repeats (fail : Fails n) : ∃ t, RepeatAt t := by
  obtain ⟨m,fst,_⟩ := least fail
  obtain ⟨u,start,all⟩ := atFirst fst
  have next := all 1
  rw [Nat.one_mul] at next
  exact ⟨_,u,_,Nat.lt_add_of_pos_right (positive m),start,next⟩

def Bound (c : Config 17) (b : ℕ) : Prop :=
  ∀ i, b≤i → c.2 (.negSucc i)=false

theorem Bound.stepBound (h : Bound c b) (g : step board c=some d) :
    Bound d (b+1) := by
  obtain ⟨⟨bit,dir,s⟩,_,rfl⟩ := Option.map_eq_some_iff.mp g
  intro i hi
  cases dir
  · change (if Int.negSucc i+(-1)=0 then bit else c.2 (Int.negSucc i+(-1)))=false
    rw [show Int.negSucc i+(-1)=Int.negSucc (i+1) by omega,ite_eq_right (by omega)]
    exact h _ (by omega)
  · change (if Int.negSucc i+1=0 then bit else c.2 (Int.negSucc i+1))=false
    rw [show Int.negSucc i+1=Int.negSucc (i-1) by omega,ite_eq_right (by omega)]
    exact h _ (by omega)

theorem Bound.support (h : Bound c b) (g : run board c t=some d) :
    Bound d (b+t) := by
  induction t generalizing d with
  | zero =>
    change some c=some d at g
    cases g
    exact h
  | succ t ih =>
    change (run board c t).bind (step board)=some d at g
    cases e : run board c t with
    | none => rw [e] at g;contradiction
    | some z =>
      rw [e] at g
      exact (ih e).stepBound g

theorem boundedOrbit {a u : ℕ} (lt : a<u) (eq : run board c a=run board c u)
    (j : ℕ) : ∃ i, i<u ∧ run board c j=run board c i := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases small : j<u
    · exact ⟨j,small,rfl⟩
    obtain ⟨i,hi,r⟩ := ih (a+(j-u)) (by omega)
    refine ⟨i,hi,?_⟩
    rw [run_add,eq,←run_add,show u+(j-u)=j by omega] at r
    exact r

theorem initialBound : Bound (view seed) 2 := by
  intro i hi
  rw [twoMarks]
  apply decide_eq_false
  omega

theorem marker (hn : 6≤n) :
    (view (row n [] [])).2 (.negSucc (n-3))=true := by
  change (one (n-3-1) (false::true::false::false::[]))[n-3]?.getD false=true
  apply (read_rep _ _ _ _).mpr
  right
  refine ⟨by omega,?_⟩
  rw [show n-3-(n-3-1)=1 by omega]
  rfl

theorem timedFail (h : RepeatAt t) : ∃ n, Fails n ∧ n≤t+3 := by
  obtain ⟨s,c,lt,g,f⟩ := h
  by_contra! bad
  let k := (t-1)/2
  have good : ∀ i, i<k → ready (6+2*i)=true := by
    intro i hi
    by_contra! no
    have w := bad (6+2*i) ⟨by omega,by omega,by simpa using no⟩
    unfold k at hi
    omega
  obtain ⟨j,small,r⟩ := boundedOrbit lt (g.trans f.symm) (80+blockTime 6 k)
  have reach := atStart good
  rw [r] at reach
  have v := marker (show 6≤6+2*k by omega)
  rw [initialBound.support reach (6+2*k-3) (by unfold k;omega)] at v
  contradiction

theorem cycleIff : (∃ t, RepeatAt t) ↔ ∃ n, Fails n := by
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨n,h,_⟩ := timedFail h
    exact ⟨n,h⟩
  · rintro ⟨_,h⟩
    exact repeats h

end TM17.Overlap
#print axioms TM17.Overlap.atFirst
#print axioms TM17.Overlap.repeats
#print axioms TM17.Overlap.timedFail
#print axioms TM17.Overlap.cycleIff
