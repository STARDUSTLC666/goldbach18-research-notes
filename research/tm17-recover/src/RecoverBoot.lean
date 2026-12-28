import RecoverFront
/-! A different filling of Q0 and a different initial label reach a
valid row from a blank tape. The subsequent reset is still incorrect. -/
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6500000
namespace TM17.Recover.Boot

def slot : Slot := some (false,true,6)
abbrev machine := table slot
def seed : Tape 17 := R 10 (zero 2 []) (zero 19 [])
def last : Tape 17 :=
  ⟨4,[true,false,false],true,false::true::false::one 13 [false]⟩

theorem startup : Go machine 607 seed (beginRow [] [false,false,false] 10) := by rfl

theorem success : Go machine 522 (beginRow [] [false,false,false] 10)
    (report 7 3 [] [false,false,false]) := by rfl

theorem reset : Go machine 380 (report 7 3 [] [false,false,false]) last := by rfl

theorem seedBlank : view seed=blank 10 := by
  refine Prod.ext rfl ?_
  funext i
  cases i with
  | negSucc i => exact allZero_zero 2 allZero_nil i
  | ofNat i =>
    cases i with
    | zero => rfl
    | succ j => exact allZero_zero 18 allZero_nil j

theorem path :
    run machine (blank 10) 607=some (view (beginRow [] [false,false,false] 10)) ∧
    run machine (blank 10) 1129=some (view (report 7 3 [] [false,false,false])) ∧
    run machine (blank 10) 1509=some (view last) ∧ step machine (view last)=none := by
  rw [←seedBlank]
  exact ⟨iterate_sound startup,iterate_sound (startup.plus success),
    iterate_sound ((startup.plus success).plus reset),rfl⟩

/-! The swap lemmas are adapted from Start17 in the Gap-J package. -/
def swap (s i : Fin 17) := if i=0 then s else if i=s then 0 else i

theorem flip (s i : Fin 17) : swap s (swap s i) = i := by
  unfold swap
  split_ifs <;> simp_all

def enc (s : Fin 17) (x : Config 17) : Config 17 := (swap s x.1,x.2)
def change (s : Fin 17) (m : Move 17) : Move 17 := (m.1,m.2.1,swap s m.2.2)
def number (M : Machine 17) (s : Fin 17) : Machine 17 := fun i =>
  let row := M (swap s i)
  (row.1.map (change s),row.2.map (change s))

theorem unc (s : Fin 17) (x : Config 17) : enc s (enc s x) = x := by
  simp [enc,flip]

theorem plainStep (M : Machine 17) (s : Fin 17) (x : Config 17) :
    step (number M s) (enc s x)=(step M x).map (enc s) := by
  unfold step enc number
  dsimp only
  rw [flip]
  cases h : x.2 0 <;> simp only [Bool.false_eq_true, ite_false, ite_true,Option.map_map] <;> rfl

theorem trace (M : Machine 17) (s : Fin 17) (t : ℕ) :
    run (number M s) (blank 0) t=(run M (blank s) t).map (enc s) := by
  induction t with
  | zero => simp [run,blank,enc,swap]; exact Eq.symm
  | succ t ih =>
    change (run (number M s) (blank 0) t).bind (step (number M s))=
      ((run M (blank s) t).bind (step M)).map (enc s)
    rw [ih]
    cases run M (blank s) t with
    | none => rfl
    | some y => exact plainStep M s y

def numbered := number machine 10

theorem fromZero :
    run numbered (blank 0) 607=some (view (beginRow [] [false,false,false] 10)) ∧
    run numbered (blank 0) 1129=some (view (report 7 3 [] [false,false,false])) ∧
    run numbered (blank 0) 1509=some (view last) ∧ step numbered (view last)=none := by
  unfold numbered
  rw [trace,trace,trace,path.1,path.2.1,path.2.2.1]
  exact ⟨rfl,rfl,rfl,rfl⟩

end TM17.Recover.Boot
#print axioms TM17.Recover.Boot.path
#print axioms TM17.Recover.Boot.fromZero
