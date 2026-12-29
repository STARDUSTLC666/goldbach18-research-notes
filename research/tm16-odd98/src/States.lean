import Observe
/-! A finite-state observer for the raw machine. It reads the state word
M N N B^(2a) M with a positive number of pairs of B states. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace TM16.Bridge
open ZeroStart S
abbrev Frame := S × (ℤ → Bool)
def view (x : Zipper S) : Frame := (x.state,cells x.back x.fore)
def step (x : Frame) : Option Frame :=
  (prog x.1 (x.2 0)).map fun (w,d,q) =>
    let shift : Int := if d then 1 else -1
    (q, fun i =>
      let j := i + shift
      if j=0 then w else x.2 j)

theorem stepView (x : Zipper S) :
    step (view x) = (tick prog x).map view := by
  rcases x with ⟨s,l,r⟩
  have center : cells l r 0 = front r := List.headD_eq_getD.symm
  simp only [view, step, center, tick]
  cases prog s (front r) with
  | none => rfl
  | some a =>
    rcases a with ⟨w,d,q⟩
    cases d
    · exact congrArg some (Prod.ext rfl (funext (fun i => (move_l l r w i).symm)))
    · exact congrArg some (Prod.ext rfl (funext (fun i => (move_r l r w i).symm)))

theorem live (x : Frame) : step x ≠ none := by
  have h := total x.1 (x.2 0)
  apply Option.isSome_iff_ne_none.mp
  rw [step,Option.isSome_map]; exact h

def see (i : S) (q : Frame → Prop) (x : Frame) : Prop :=
  x.1=i ∧ ∃ y, step x = some y ∧ q y

def runB : ℕ → Frame → Prop
  | 0 => see B (fun x => x.1=M)
  | k+1 => see B (runB k)

def word (k : ℕ) := see M (see N (see N (runB k)))
def signal (x : Frame) := ∃ k : ℕ, k%2=1 ∧ word k x

theorem atState (q : Frame → Prop) (j s : S) (l r : Bits) :
    see j q (view ⟨s,l,r⟩) ↔
      s=j ∧ ∃ y, tick prog ⟨s,l,r⟩ = some y ∧ q (view y) := by
  unfold see
  rw [stepView]
  cases tick prog ⟨s,l,r⟩ <;> simp [view]

theorem countB (s : S) (l r : Bits) (k : ℕ) :
    runB k (view ⟨s,l,r⟩) ↔ s=B ∧ ones r=k := by
  induction k generalizing s l r with
  | zero =>
    rw [runB,atState]
    by_cases h : s=B
    · subst s
      cases r with
      | nil => simp [tick,front,prog,swing,view,ones]
      | cons a r => cases a <;> simp [tick,front,prog,swing,view,ones]
    · simp [h]
  | succ k ih =>
    rw [runB,atState]
    by_cases h : s=B
    · subst s
      cases r with
      | nil => simp [tick,front,prog,swing,ih,ones]
      | cons a r =>
        cases a <;> simp [tick,front,prog,swing,ih,ones]
        omega
    · simp [h]

theorem wordView (k : ℕ) (x : Zipper S) :
    word k (view x) ↔ x.state=M ∧
      ∃ t, x.fore=false::false::true::t ∧ ones t=k := by
  obtain ⟨s,l,r⟩ := x
  unfold word
  rw [atState]
  by_cases h : s=M
  · subst s
    rcases r with _|⟨a,r⟩
    · simp [tick,front,prog,swing,atState,countB]
    cases a
    · rcases r with _|⟨b,r⟩
      · simp [tick,front,prog,swing,atState,countB]
      cases b
      · rcases r with _|⟨d,r⟩
        · simp [tick,front,prog,swing,atState,countB]
        cases d <;> simp [tick,front,prog,swing,atState,countB]
      · simp [tick,front,prog,swing,atState]
    · simp [tick,front,prog,swing,atState]
  · simp [h]

theorem signalView (x : Zipper S) : signal (view x) ↔ alarm x=true := by
  simp only [signal,wordView]
  obtain ⟨s,l,r⟩ := x
  by_cases h : s=M
  · subst s
    rcases r with _|⟨a,r⟩
    · simp [alarm]
    cases a
    · rcases r with _|⟨b,r⟩
      · simp [alarm]
      cases b
      · rcases r with _|⟨d,r⟩
        · simp [alarm]
        cases d <;> simp [alarm]
      · simp [alarm]
    · simp [alarm]
  · cases s <;> first | contradiction | simp [alarm]

end TM16.Bridge
#print axioms TM16.Bridge.signalView
