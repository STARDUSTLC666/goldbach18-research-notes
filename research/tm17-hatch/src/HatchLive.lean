import HatchBoot
/-! On a blank right side, no future pair of configurations coincides.
The orbit argument adapts R85 NextBound. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace TM17.Hatch
variable {n t b : ℕ} {c d : Config 17}

theorem boundedOrbit {a u : ℕ} (lt : a<u) (eq : run machine c a=run machine c u)
    (j : ℕ) : ∃ i, i<u ∧ run machine c j=run machine c i := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases small : j<u
    · exact ⟨j,small,rfl⟩
    obtain ⟨i,hi,r⟩ := ih (a+(j-u)) (by omega)
    refine ⟨i,hi,?_⟩
    rw [run_add,eq,←run_add,show u+(j-u)=j by omega] at r
    exact r


def East (c : Config 17) (b : ℕ) : Prop := ∀ i : ℕ, b<i → c.2 (i:ℤ)=false

theorem East.next (h : East c b) (g : step machine c=some d) : East d (b+1) := by
  obtain ⟨⟨bit,dir,s⟩,_,rfl⟩ := Option.map_eq_some_iff.mp g
  intro i hi
  cases dir
  · change (if (i:ℤ)+(-1)=0 then bit else c.2 ((i:ℤ)+(-1)))=false
    rw [show (i:ℤ)+(-1)=((i-1:ℕ):ℤ) by omega,ite_eq_right (by omega)]
    exact h _ (by omega)
  · change (if (i:ℤ)+1=0 then bit else c.2 ((i:ℤ)+1))=false
    rw [ite_eq_right (by omega)]
    exact h (i+1) (by omega)

theorem East.support (h : East c b) (g : run machine c t=some d) :
    East d (b+t) := by
  induction t generalizing d with
  | zero =>
    change some c=some d at g
    cases g
    exact h
  | succ t ih =>
    change (run machine c t).bind (step machine)=some d at g
    cases e : run machine c t with
    | none => rw [e] at g;contradiction
    | some z =>
      rw [e] at g
      exact (ih e).next g


def Live (c : Config 17) : Prop := ∀ i j, i<j → run machine c i ≠ run machine c j
def Stops (c : Config 17) (t : ℕ) : Prop :=
  ∃ d, run machine c t=some d ∧ step machine d=none
def Halts (c : Config 17) : Prop := ∃ t, Stops c t

theorem Stops.later (h : Stops c t) (gt : t<n) : run machine c n=none := by
  obtain ⟨z,g,s⟩ := h
  have f : run machine c (t+1)=none := by
    change (run machine c t).bind (step machine) = none
    rw [g]
    exact s
  rw [show n=t+1+(n-(t+1)) by omega,run_add,f]
  rfl

theorem Stops.unique (h : Stops c t) (g : Stops c n) : t=n := by
  have aux {i j : ℕ} (p : Stops c i) (q : Stops c j) : j≤i := by
    by_contra! gt
    obtain ⟨z,hit,_⟩ := q
    rw [p.later gt] at hit
    contradiction
  exact Nat.le_antisymm (aux g h) (aux h g)

theorem pointStop {x : Tape 17} {q : ℕ} {l r : Bits}
    (g : Go machine t x (point 1 q l r)) : Stops (view x) t :=
  ⟨_,iterate_sound g,halt _ _ _⟩

theorem Live.never (h : Live c) : ¬ Halts c := by
  rintro ⟨u,g⟩
  exact h (u+1) (u+2) (by omega) ((g.later (by omega)).trans (g.later (by omega)).symm)

theorem Live.before (h : Live d) (g : run machine c t=some d) : Live c := by
  intro i j lt eq
  apply h i j lt
  have e : run machine c (i+t) = run machine c (j+t) := by rw [run_add,run_add,eq]
  rw [Nat.add_comm i t,Nat.add_comm j t,run_add,run_add,g] at e
  exact e

theorem raised (k : ℕ) (l : Bits) :
    Go machine (fillTime k+6*(k+1))
      (ctr l (zero (2*k) [false])) (ctr l (zero (2*k) [true])) :=
  (fill k _ _).plus (carry k _ _)

theorem dockZero (l : Bits) {r : Bits} (h : AllZero r) :
    view (ctr l r)=view (dock l []) := by
  refine Prod.ext rfl ?_
  funext i
  cases i with
  | negSucc j => rfl
  | ofNat j =>
    cases j with
    | zero => rfl
    | succ j => exact (allZero_zero 2 h j).trans (allZero_nil j).symm

theorem high (k : ℕ) (l : Bits) :
    (view (ctr l (zero (2*k) [true]))).2 (↑(2*k+3:ℕ))=true := by
  change (rep false (2*k) [true])[2*k]?.getD false=true
  exact (read_rep _ _ _ _).mpr (.inr ⟨le_rfl,by rw [Nat.sub_self];rfl⟩)

theorem fresh (l : Bits) : Live (view (dock l [])) := by
  intro i j lt eq
  have a := iterate_sound (raised j l)
  rw [dockZero _ (allZero_zero _ (allZero_cons allZero_nil))] at a
  obtain ⟨u,hu,path⟩ := boundedOrbit lt eq (fillTime j+6*(j+1))
  rw [path] at a
  have east : East (view (dock l [])) 0 := by
    intro m hm
    cases m with
    | zero => omega
    | succ m => exact allZero_nil m
  have bit := high j l
  rw [east.support a (2*j+3) (by omega)] at bit
  contradiction

theorem blankLive : Live (blank 3) := by
  rw [←view_vacant]
  exact fresh []

end TM17.Hatch
#print axioms TM17.Hatch.Stops.unique
#print axioms TM17.Hatch.fresh
#print axioms TM17.Hatch.blankLive
