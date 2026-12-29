import PhaseTwo
/-! The runaway q=2 trajectory only needs one preceding zero.
The cells further left can hold arbitrary residue. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace TM17.Phase.Shift
open Split (trialCost)

def state (p : ℕ) (l r : Bits) := gate 2 0 (one (p+1) (false::l)) (false::false::r)
variable (f : Free)
theorem grow (p : ℕ) (l r : Bits) :
    Go (table f) (cost p) (state p l (false::false::r)) (state (p+2) l r) := by
  let w := tail (false::false::r)
  let x := QueueColor.counter code labels 0 0 1 p l w
  have first : Go (table f) 16 (state p l (false::false::r)) x := by
    have head : Go (table f) 7 (state p l (false::false::r))
        (QueueColor.counter code labels 0 0 0 (p+1) l w) := rfl
    exact head.plus (QueueColor.wrap (rules f) 0 0 p l w)
  have a := QueueColor.beginTrial (rules f) 0 p l w
  obtain ⟨b,prop,g⟩ := QueueColor.bounded (rules f) 0 p (p+2) (by omega) l w
  have eq : b=0 := Nat.eq_zero_of_le_zero prop.2.1
  subst b
  have bound : 0+4≤trialCost 0 p := by rw [trialCost];unfold Split.passCost;omega
  have next := dropPrefix f a g bound
  have finish : Go (table f) 16 (QueueColor.gate code labels (p+2) 0 l w)
      (state (p+2) l r) := rfl
  exact ((first.plus next).plus finish).time (by
    have h := reloadTwo p
    change 12+trialCost 0 p=_ at h
    unfold cost
    omega)

def epoch (p : ℕ) (l : Bits) := view (state p l [])
theorem pad (p : ℕ) (l : Bits) :
    epoch p l = view (state p l [false,false]) := by
  apply Prod.ext
  · rfl
  funext i
  cases i with
  | negSucc => rfl
  | ofNat j =>
    cases j with
    | zero => rfl
    | succ j =>
      exact (allZero_zero 2 allZero_nil j).trans (allZero_zero 4 allZero_nil j).symm

theorem stages (p : ℕ) (l : Bits) (i : ℕ) :
    ∃ t, i≤t ∧ run (table f) (epoch p l) t=some (epoch (p+2*i) l) := by
  induction i with
  | zero => exact ⟨0,le_rfl,rfl⟩
  | succ i ih =>
    obtain ⟨t,h,g⟩ := ih
    refine ⟨t+cost (p+2*i),by unfold cost;omega,?_⟩
    rw [run_add,g,Option.bind_some,pad (p+2*i),show p+2*(i+1)=p+2*i+2 by omega]
    exact iterate_sound (grow f _ l [])

theorem separate (l : Bits) {a b : ℕ} (lt : a<b) : epoch a l ≠ epoch b l := by
  intro eq
  have read := congrArg (fun x : Config 17 => x.2 (.negSucc (a+5))) eq
  change (one (a+1) (false::l))[a+1]?.getD false =
    (one (b+1) (false::l))[a+1]?.getD false at read
  have large : (one (b+1) (false::l))[a+1]?.getD false=true :=
    (read_rep _ _ _ _).mpr (.inl ⟨by omega,rfl⟩)
  have bad := (read_rep _ _ _ _).mp (read.trans large)
  simp at bad

variable {v : Free} {x : Config 17} {u p : ℕ} {l : Bits}

theorem escape (g : run (table v) x u=some (epoch p l)) (t : ℕ) :
    run (table v) x t ≠ none := by
  intro dead
  obtain ⟨j,h,b⟩ := stages v p l t
  have a : run (table v) x (u+j)=some (epoch (p+2*t) l) := by
    rw [run_add,g,Option.bind_some,b]
  rw [show u+j=t+(u+j-t) by omega,run_add,dead] at a
  contradiction

theorem distinct (g : run (table v) x u=some (epoch p l)) {a b : ℕ} (lt : a<b) :
    run (table v) x a ≠ run (table v) x b := by
  intro rep
  have small (t : ℕ) : ∃ j<b, run (table v) x j=run (table v) x t := by
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      by_cases short : t<b
      · exact ⟨t,short,rfl⟩
      obtain ⟨j,z,h⟩ := ih (a+(t-b)) (by omega)
      refine ⟨j,z,h.trans ?_⟩
      conv => rhs;rw [show t=b+(t-b) by omega,run_add]
      rw [run_add,rep]
  have high (n : ℕ) : ∃ k : ℕ, ∀ j<n, ∀ i≥k,
      run (table v) x j ≠ some (epoch (p+2*i) l) := by
    induction n with
    | zero => exact ⟨0,by intros;omega⟩
    | succ n ih =>
      obtain ⟨k,h⟩ := ih
      by_cases e : ∃ d, run (table v) x n=some (epoch (p+2*d) l)
      · obtain ⟨d,w⟩ := e
        refine ⟨k+d+1,?_⟩
        intro j hj i hi h'
        by_cases r : j=n
        · subst j
          exact separate l (show p+2*d<p+2*i by omega) (Option.some.inj (w.symm.trans h'))
        exact h j (by omega) i (by omega) h'
      refine ⟨k,?_⟩
      intro j hj i hi h'
      by_cases r : j=n
      · subst j
        exact e ⟨_,h'⟩
      exact h j (by omega) _ hi h'
  obtain ⟨k,h⟩ := high b
  obtain ⟨t,_,w⟩ := stages v p l k
  obtain ⟨j,s,eq⟩ := small (u+t)
  apply h _ s k le_rfl
  rw [eq,run_add,g,Option.bind_some,w]

end TM17.Phase.Shift
#print axioms TM17.Phase.Shift.grow
#print axioms TM17.Phase.Shift.escape
#print axioms TM17.Phase.Shift.distinct
