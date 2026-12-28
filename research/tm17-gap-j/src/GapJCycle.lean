import GapJRound
/-!
Modified from skayla2007's submission, developed with OpenAI Codex,
in CGandGameEngineLearner/goldbach-proofs (Apache-2.0), revision
72da4dbca55f66fa6244700cfb5bf848726a9e13. See NOTICE for the earlier
skayla2007 and Google DeepMind Cryptids work. This 17-state local
controller has J0 set to 1LD and starts in J. It performs unbounded
trial computations but does not implement the desired Goldbach search.
-/
/-!
# A growing sequence on the blank tape

Taking the same phase after two putative equal configurations contradicts
a readable cell at the boundary of the newly appended left block.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace TM17.Gap.J

def pile : ℕ → Bits
  | 0 => []
  | n+1 => stack 23 (stack 31 (pile n))

def clock (n : ℕ) := 88+193526*n

theorem path (n : ℕ) : run machine (blank 9) (clock n)=some (entry 5 2 (pile n)) := by
  induction n with
  | zero => exact boot
  | succ n ih =>
    rw [show clock (n+1)=clock n+193526 by unfold clock;omega,run_add,ih,Option.bind_some]
    exact fullRound _

theorem present (t : ℕ) : ∃ y, run machine (blank 9) t=some y := by
  have h := path t
  rw [show clock t=t+(clock t-t) by unfold clock;omega,run_add] at h
  obtain ⟨y,g,_⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨y,g⟩

theorem skipBlock (n i : ℕ) : (pile (n+1))[i+58]?=(pile n)[i]? := by rfl

theorem afterLast (n : ℕ) : (pile n)[58*n]?.getD false=false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,skipBlock]
    exact ih

theorem beforeLast {i j : ℕ} (lt : i<j) : (pile j)[58*i]?.getD false=true := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => omega
    | succ j => rfl
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [Nat.mul_succ,skipBlock]
      exact ih (by omega)

theorem separate {i j : ℕ} (lt : i<j) : entry 5 2 (pile i)≠entry 5 2 (pile j) := by
  intro e
  have cell : (entry 5 2 (pile i)).2 (.negSucc (58*i+7))=false := afterLast i
  have one : (entry 5 2 (pile j)).2 (.negSucc (58*i+7))=true := beforeLast lt
  rw [e,one] at cell
  contradiction

theorem period {i j : ℕ} (lt : i<j)
    (e : run machine (blank 9) i=run machine (blank 9) j)
    (t : ℕ) (ge : i≤t) (m : ℕ) :
    run machine (blank 9) t=run machine (blank 9) (t+m*(j-i)) := by
  have step (s : ℕ) (lo : i≤s) :
      run machine (blank 9) s=run machine (blank 9) (s+(j-i)) := by
    have lifted : run machine (blank 9) (i+(s-i))=run machine (blank 9) (j+(s-i)) := by
      rw [run_add,run_add,e]
    rwa [show i+(s-i)=s by omega,show j+(s-i)=s+(j-i) by omega] at lifted
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul,←Nat.add_assoc]
    exact ih.trans (step _ (by omega))

theorem neverRepeats (i j : ℕ) (lt : i<j) :
    run machine (blank 9) i≠run machine (blank 9) j := by
  intro eq
  have h := period lt eq (clock i) (by unfold clock;omega) 193526
  rw [show clock i+193526*(j-i)=clock j by unfold clock;omega,path,path] at h
  exact separate lt (Option.some.inj h)

end TM17.Gap.J
#print axioms TM17.Gap.J.path
#print axioms TM17.Gap.J.present
#print axioms TM17.Gap.J.separate
#print axioms TM17.Gap.J.neverRepeats
