import JumpRow
/-! Two of the right-return tables advance twice from the prepared
pair (3,3). Their unbounded tails drift to the right in state F. -/
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 26000
namespace TM17.Jump.Twice
open Turn (point)

def word (p : ℕ) := point p 3 [] (zero (13-p) [])
def id (b : Bool) : Variant := if b then 12 else 13
def stage1 (b : Bool) := if b then 236 else 230
def stage2 (b : Bool) := if b then 568 else 556
def finalTime (b : Bool) := if b then 2309 else 2285

def marks := one 2 (false::one 4 (false::one 6 (false::one 4 [false,false])))
def drift (i : ℕ) : Tape 17 := ⟨5,zero i marks,false,[]⟩

theorem first (b : Bool) :
    Go (table (id b) none) (stage1 b) (word 3) (word 5) := by
  unfold Go
  cases b <;> decide +kernel

theorem second (b : Bool) :
    Go (table (id b) none) (stage2 b-stage1 b) (word 5) (word 7) := by
  unfold Go
  cases b <;> decide +kernel

theorem last (b : Bool) :
    Go (table (id b) none) (finalTime b-stage2 b) (word 7) (drift 0) := by
  unfold Go
  cases b <;> decide +kernel

theorem tail (b : Bool) (i : ℕ) :
    Go (table (id b) none) (finalTime b+i) (word 3) (drift i) := by
  induction i with
  | zero =>
    exact (((first b).plus (second b)).plus (last b)).time (by cases b <;> decide)
  | succ i ih =>
    rw [←Nat.add_assoc]
    exact ih.plus (show Go (table (id b) none) 1 (drift i) (drift (i+1)) from rfl)

theorem separated (u v : ℕ) (le : v≤u) :
    (view (drift u)).2 (.negSucc v)=true ↔ u=v := by
  change (rep false u marks)[v]?.getD false=true ↔ _
  rw [read_rep]
  constructor
  · rintro (h|h)
    · cases h.2
    · omega
  · rintro rfl
    exact Or.inr ⟨le,by rw [Nat.sub_self];rfl⟩

theorem distinct (b : Bool) {u v : ℕ} (lt : v<u) :
    run (table (id b) none) (view (word 3)) v ≠ run (table (id b) none) (view (word 3)) u := by
  intro h
  have e := congrArg (fun z => z.bind (fun x => run (table (id b) none) x (finalTime b))) h
  change (run _ _ _).bind _ = (run _ _ _).bind _ at e
  rw [←run_add,←run_add,Nat.add_comm v,Nat.add_comm u,iterate_sound (tail b v),
    iterate_sound (tail b u),Option.some.injEq] at e
  have hit := (separated v v le_rfl).mpr rfl
  rw [e] at hit
  exact (Nat.ne_of_gt lt) ((separated u v lt.le).mp hit)

end TM17.Jump.Twice
#print axioms TM17.Jump.Twice.first
#print axioms TM17.Jump.Twice.second
#print axioms TM17.Jump.Twice.tail
#print axioms TM17.Jump.Twice.distinct
