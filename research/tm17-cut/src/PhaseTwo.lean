import PhaseRows
/-! At q=2 the only available divisor is one. Starting the machine
on the smallest pair produces an unconditional infinite growing
trajectory under every completion of the five free instructions.
This obstructs one particular way of choosing an initial row. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace TM17.Phase
open Split (sweepCost trialCost testTime)

theorem oneCost (t : ℕ) : sweepCost 0 t=t*t+10*t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [sweepCost,ite_eq_left (show t%(0+1)=0 from Nat.mod_one t),ih]
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega

theorem reloadTwo (p : ℕ) : reload p 2=p*p+11*p+20 := by
  change 12+trialCost 0 p=_
  rw [trialCost]
  unfold Split.passCost
  rw [oneCost]
  omega

def cost (p : ℕ) := p*p+11*p+36

variable (f : Free)

theorem two (p : ℕ) (l r : Bits) :
    Go (table f) (cost p) (accepted p 2 l (false::false::r)) (accepted (p+2) 2 l r) := by
  obtain ⟨a,h,g⟩ := restart f p (q:=2) (by decide)
  have small := h.2.1
  have a0 : a=0 := by omega
  subst a
  have first : Go (table f) 8 (out (p+2) 0 l (false::false::r))
      (trial 2 (back (p+2) l) (false::false::r)) := rfl
  have last : Go (table f) 8 (trial 2 (back (p+2) l) (false::false::r))
      (accepted (p+2) 2 l r) := rfl
  exact (((g l (false::false::r)).plus first).plus last).time
    (by rw [reloadTwo];unfold cost;omega)

def start := view (point 2 2 [] [false,false])
def stage (i : ℕ) := view (accepted (2+2*i) 2 [] [])
def clock : ℕ → ℕ
  | 0 => 24
  | i+1 => clock i+cost (2+2*i)

theorem length (i : ℕ) : i≤clock i := by
  induction i with
  | zero => omega
  | succ k ih => rw [clock];unfold cost;omega

theorem extend (p : ℕ) :
    view (accepted p 2 [] [])=view (accepted p 2 [] [false,false]) := by
  apply Prod.ext
  · rfl
  funext i
  cases i with
  | negSucc => rfl
  | ofNat j =>
    cases j with
    | zero => rfl
    | succ j =>
      change [false,false][j]?.getD false=[false,false,false,false][j]?.getD false
      exact (allZero_zero 2 allZero_nil j).trans (allZero_zero 4 allZero_nil j).symm

theorem stages (i : ℕ) : run (table f) start (clock i)=some (stage i) := by
  induction i with
  | zero =>
    exact iterate_sound (show Go (table f) 24 (point 2 2 [] [false,false]) (accepted 2 2 [] []) from rfl)
  | succ i ih =>
    rw [clock,run_add,ih,Option.bind_some]
    unfold stage
    rw [extend (2+2*i),show 2+2*(i+1)=2+2*i+2 by omega]
    exact iterate_sound (two f _ [] [])

theorem live (t : ℕ) : run (table f) start t≠none := by
  intro dead
  have g := stages f t
  have e : clock t=t+(clock t-t) := by have := length t;omega
  rw [e,run_add,dead] at g
  contradiction

theorem support (t : ℕ) {x : Config 17} (g : run (table f) start t=some x)
    (i : ℤ) (h : i< -4-(t:ℤ)) : x.2 i=false := by
  induction t generalizing x i with
  | zero =>
    obtain rfl : start=x := Option.some.inj g
    cases i with
    | ofNat j => change (j:ℤ)< -4-(0:ℤ) at h;omega
    | negSucc j =>
      change [false,true,true,false,false][j]?.getD false=false
      rcases j with _|_|_|_|_|j <;> first | rfl | omega
  | succ t ih =>
    rw [run_add] at g
    obtain ⟨z,a,b⟩ := Option.bind_eq_some_iff.mp g
    change step (table f) z=some x at b
    obtain ⟨⟨w,d,s⟩,_,rfl⟩ := Option.map_eq_some_iff.mp b
    cases d
    · change (if i+(-1)=0 then w else z.2 (i+(-1)))=false
      rw [ite_eq_right (by omega)]
      exact ih a _ (by omega)
    change (if i+1=0 then w else z.2 (i+1))=false
    rw [ite_eq_right (by omega)]
    exact ih a _ (by omega)

theorem markAt (i : ℕ) : (stage i).2 (.negSucc (6+2*i))=true := by
  change (one 3 (false::one (2+2*i+1) [false,false]))[6+2*i]?.getD false=true
  rw [show 6+2*i=2+2*i+4 by omega]
  change (one (2+2*i+1) [false,false])[2+2*i]?.getD false=true
  exact (read_rep _ _ _ _).mpr (.inl ⟨by omega,rfl⟩)

theorem noRepeat {a b : ℕ} (lt : a<b) :
    run (table f) start a≠run (table f) start b := by
  intro rep
  have small (u : ℕ) : ∃ j<b, run (table f) start j=run (table f) start u := by
    induction u using Nat.strong_induction_on with
    | ind u ih =>
      by_cases short : u<b
      · exact ⟨u,short,rfl⟩
      obtain ⟨j,l,h⟩ := ih (a+(u-b)) (by omega)
      refine ⟨j,l,h.trans ?_⟩
      conv => rhs;rw [show u=b+(u-b) by omega,run_add]
      rw [run_add,rep]
  obtain ⟨j,l,g⟩ := small (clock b)
  have d := support f _ (g.trans (stages f b)) (.negSucc (6+2*b)) (by omega)
  rw [markAt] at d
  contradiction

end TM17.Phase
#print axioms TM17.Phase.two
#print axioms TM17.Phase.stages
#print axioms TM17.Phase.live
#print axioms TM17.Phase.noRepeat
