import Unary
import Starts
/-! A regular observer of the uninterrupted control stream. No tape
coordinates enter the definition of Word. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace TM16.Bridge
open ZeroStart S

def leadOnes : Bits → ℕ
  | true::r => 1+leadOnes r
  | _ => 0

def seeHere (s : S) (q : Frame → Prop) (x : Frame) : Prop :=
  x.1=s ∧ ∃ y, step x=some y ∧ q y
def runP : ℕ → Frame → Prop
  | 0 => seeHere P (fun x => x.1=Q)
  | k+1 => seeHere P (runP k)

/-- At offsets 0, 1, 2 read M, O, P. From offset 9 read k+1 copies
of P, followed by Q. The other six positions are unrestricted. -/
def Word (k : ℕ) (x : Frame) : Prop :=
  x.1=M ∧ (iter step x 1).map Prod.fst=some O ∧
    (iter step x 2).map Prod.fst=some P ∧ ∃ y, iter step x 9=some y ∧ runP k y
def oddWord (x : Frame) : Prop := ∃ k,k%2=1 ∧ Word k x

theorem seeZip (q : Frame → Prop) (j s : S) (l r : Bits) :
    seeHere j q (view ⟨s,l,r⟩) ↔
      s=j ∧ ∃ y, tick prog ⟨s,l,r⟩ = some y ∧ q (view y) := by
  unfold seeHere
  rw [stepView]
  cases tick prog ⟨s,l,r⟩ <;> simp [view]

theorem countP (s : S) (l r : Bits) (k : ℕ) :
    runP k (view ⟨s,l,r⟩) ↔ s=P ∧ leadOnes r=k := by
  induction k generalizing s l r with
  | zero =>
    rw [runP,seeZip]
    by_cases h : s=P
    · subst s
      cases r with
      | nil => simp [tick,front,prog,swing,view,leadOnes]
      | cons a r => cases a <;> simp [tick,front,prog,swing,view,leadOnes]
    · simp [h]
  | succ k ih =>
    rw [runP,seeZip]
    by_cases h : s=P
    · subst s
      cases r with
      | nil => simp [tick,front,prog,swing,ih,leadOnes]
      | cons a r =>
        cases a <;> simp [tick,front,prog,swing,ih,leadOnes]
        omega
    · simp [h]

def zTag (z : Zipper S) (i : ℕ) := (iter (tick prog) z i).map Zipper.state
def zLen (z : Zipper S) :=
  (iter (tick prog) z 9).map (fun x => (x.state,leadOnes x.fore))

theorem wordZip (k : ℕ) (z : Zipper S) :
    Word k (view z) ↔ z.state=M ∧ zTag z 1=some O ∧
      zTag z 2=some P ∧ zLen z=some (P,k) := by
  unfold Word zTag zLen
  rw [iterView,iterView,iterView]
  cases iter (tick prog) z 9 with
  | none => simp
  | some y =>
    obtain ⟨s,l,r⟩ := y
    simp only [Option.map_some, Option.some.injEq, exists_eq_left', countP, Prod.mk.injEq]
    cases iter (tick prog) z 1 <;> cases iter (tick prog) z 2 <;> rfl

def warning (z : Zipper S) : Bool :=
  decide (z.state=M) && decide (zTag z 1=some O) && decide (zTag z 2=some P) &&
  match zLen z with
  | some (P,k) => decide (k%2=1)
  | _ => false

theorem warnZip (z : Zipper S) : oddWord (view z) ↔ warning z=true := by
  simp only [oddWord,wordZip,warning,Bool.and_eq_true,decide_eq_true_eq]
  cases zLen z with
  | none => simp
  | some a =>
    obtain ⟨s,i⟩ := a
    cases s <;> simp
    tauto

theorem markAt (k q : ℕ) (l r : Bits) :
    Word k (view (settle 0 q l r)) ↔ q+2=k := by
  rw [wordZip]
  have length : leadOnes (block (q+1) r)=q+1 := by
    suffices ∀ a, leadOnes (block a r)=a from this _
    intro a
    induction a with
    | zero => rfl
    | succ a ih =>
      unfold block at *
      rw [pad_s,leadOnes,ih,Nat.add_comm]
  change (M=M ∧ some O=some O ∧ some P=some P ∧
    some (P,1+leadOnes (block (q+1) r))=some (P,k)) ↔ _
  simp [length]
  omega

theorem warnMark (q : ℕ) (l r : Bits) :
    warning (settle 0 q l r)=true ↔ q%2=1 := by
  rw [←warnZip]
  simp only [oddWord,markAt]
  constructor
  · rintro ⟨k,b,c⟩
    omega
  · exact fun h => ⟨q+2,by omega,rfl⟩

end TM16.Bridge
#print axioms TM16.Bridge.wordZip
#print axioms TM16.Bridge.warnMark
