import InferRules
import TmGoldbach17BlankSearch
/-! A complete table specified by two destinations. The renamed machine
uses the integer-indexed, head-relative tape of the blank search task. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace Infer105
open ZeroStart

def ix (n : ℕ) : Fin 16 := ⟨n%16,Nat.mod_lt _ (by decide)⟩
def table (v : ℕ) : Table := fun q b => readSlot ix (slot v (2*q.val+b.toNat))
def encoded (e : Q) (u : Instr (Fin 16)) : Instr (Fin 16) := (u.1,u.2.1,e u.2.2.val)
abbrev Tape := ℤ → Bool
abbrev Frame := Fin 16 × Tape
abbrev Zip := Zipper (Fin 16)
def step (m : Table) (c : Frame) : Option Frame :=
  (m c.1 (c.2 0)).map fun (w,d,q) =>
    let move : ℤ := if d then 1 else -1
    (q,fun i => let j := i+move; if j=0 then w else c.2 j)
def image (e : Q) (z : Zip) : Frame := (e z.state.val,cells z.back z.fore)
def Link (m : Table) (v : ℕ) (e : Q) : Prop :=
  ∀ s : Fin 16, ∀ b, m (e s.val) b=(table v s b).map (encoded e)
variable {m : Table} {v : ℕ} {e : Q}

theorem decodes (u : ℕ) (e : Q) : (readSlot ix u).map (encoded e)=readSlot e u := by
  unfold readSlot
  split
  · rfl
  · simp [encoded,ix]

theorem connects (h : ∀ j, j<32 → Entry m e v j) : Link m v e := by
  intro s b
  unfold table
  rw [decodes]
  let j := 2*s.val+b.toNat
  have u : j<32 := by unfold j;cases b <;> simp <;> omega
  have a : j/2=s.val := by
    have : b.toNat ≤ 1 := by cases b <;> decide
    unfold j
    omega
  have c : (j%2==1)=b := by unfold j;cases b <;> simp
  have t := h j u
  rw [Entry,a,c] at t
  exact t

theorem idx (s : Fin 16) : ix s.val=s := Fin.ext (Nat.mod_eq_of_lt s.isLt)
theorem linkSelf (v : ℕ) : Link (table v) v ix := by
  intro s b
  rw [idx]
  cases table v s b with
  | none => rfl
  | some u => simp [encoded,idx]

def digits : List ℕ := [0,2,13,32,34,45,208,210,221]
theorem nine {v : ℕ} : allowed v=true ↔ v ∈ digits := by
  simp [allowed,digits]
  omega

theorem classLink (h : Classified m) :
    ∃ v e, v ∈ digits ∧ Numbering e ∧ Link m v e := by
  obtain ⟨d,u,a,n,c⟩ := h
  exact ⟨d,u,nine.mp a,n,connects c⟩

theorem stepMap (h : Link m v e) (z : Zip) :
    step m (image e z) = (tick (table v) z).map (image e) := by
  obtain ⟨q,l,r⟩ := z
  have c : cells l r 0=front r := List.headD_eq_getD.symm
  simp only [step,image,c,tick]
  rw [h q (front r)]
  cases table v q (front r) with
  | none => rfl
  | some u =>
    obtain ⟨w,d,s⟩ := u
    cases d
    · exact congrArg some (Prod.ext rfl (funext (fun i => (move_l l r w i).symm)))
    · exact congrArg some (Prod.ext rfl (funext (fun i => (move_r l r w i).symm)))

theorem runMap (h : Link m v e) (z : Zip) (k : ℕ) :
    iter (step m) (image e z) k=(iter (tick (table v)) z k).map (image e) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (iter _ _ k).bind _ = ((iter _ _ k).bind _).map _
    rw [ih]
    cases iter (tick (table v)) z k with
    | none => rfl
    | some u => exact stepMap h u

theorem stopsMap (h : Link m v e) (z : Zip) (k : ℕ) :
    Stops (step m) (image e z) k ↔ Stops (tick (table v)) z k := by
  unfold Stops
  rw [runMap h]
  cases iter (tick (table v)) z k with
  | none => simp
  | some u => simp [stepMap h]

def zero : Tape := fun _ => false
theorem blankView (e : Q) (s : Fin 16) : image e (seed s)=(e s.val,zero) := by
  refine Prod.ext rfl (funext fun i => ?_)
  cases i <;> simp [image,seed,cells,zero]
end Infer105
#print axioms Infer105.stopsMap
