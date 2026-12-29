import Control
/-! Online realization using the previous nine labels and two flags.
The current label is available before updating either flag. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace TM16.Bridge
open S

def headMark (u : ℕ) := tag u=M ∧ tag (u+1)=O ∧ tag (u+2)=P
def startNow (t : ℕ) : Bool :=
  decide (9 ≤ t ∧ tag (t-9)=M ∧ tag (t-8)=O ∧ tag (t-7)=P)

def flags : ℕ → Bool × Bool
  | 0 => (false,false)
  | t+1 =>
    let x := flags t
    if tag t=P then (x.2,x.1 || startNow t) else (false,false)

def online (t : ℕ) : Bool := decide (tag t=Q) && (flags t).1

def present (t b : ℕ) : Prop :=
  ∃ u k, 0 < k ∧ k%2=b ∧ headMark u ∧
    (∀ i, i < k → tag (u+9+i)=P) ∧ t=u+9+k

theorem advanceFlags (t b : ℕ) (small : b≤1) :
    present (t+1) b ↔ tag t=P ∧ (present t (1-b) ∨ (b=1 ∧ startNow t=true)) := by
  constructor
  · rintro ⟨u,k,pos,ev,w,run,eq⟩
    have p := run (k-1) (by omega)
    rw [show u+9+(k-1)=t by omega] at p
    refine ⟨p,?_⟩
    by_cases single : k=1
    · right
      refine ⟨by omega,?_⟩
      rw [startNow,decide_eq_true_eq,show t-9=u by omega,
        show t-8=u+1 by omega,show t-7=u+2 by omega]
      exact ⟨by omega,w⟩
    left
    exact ⟨u,k-1,by omega,by omega,w,fun i a => run i (by omega),by omega⟩
  · rintro ⟨p,h⟩
    rcases h with ⟨u,k,pos,ev,w,run,eq⟩|⟨e,g⟩
    · refine ⟨u,k+1,by omega,by omega,w,?_,by omega⟩
      intro i hi
      by_cases a : i < k
      · exact run i a
      rwa [show u+9+i=t by omega]
    rw [startNow,decide_eq_true_eq] at g
    obtain ⟨age,w⟩ := g
    rw [show t-8=t-9+1 by omega,show t-7=t-9+2 by omega] at w
    refine ⟨t-9,1,by decide,by omega,w,?_,by omega⟩
    intro i hi
    rwa [show t-9+9+i=t by omega]

theorem flagsSpec (t : ℕ) :
    ((flags t).1=true ↔ present t 0) ∧ ((flags t).2=true ↔ present t 1) := by
  induction t with
  | zero =>
    simp [flags,present]
    constructor <;> intros <;> omega
  | succ t ih =>
    rw [advanceFlags t 0 (by decide),advanceFlags t 1 (by decide),flags]
    by_cases h : tag t=P <;> simp [h,ih.1,ih.2]

theorem onlineIff (t : ℕ) : online t=true ↔ hit t := by
  rw [online,Bool.and_eq_true,decide_eq_true_eq,(flagsSpec t).1]
  constructor
  · rintro ⟨endQ,u,k,pos,ev,⟨a,b,c⟩,run,rfl⟩
    exact ⟨u,k,pos,ev,⟨a,b,c,run,endQ⟩,rfl⟩
  · rintro ⟨u,k,pos,ev,⟨a,b,c,run,endQ⟩,rfl⟩
    exact ⟨endQ,u,k,pos,ev,⟨a,b,c⟩,run,rfl⟩
end TM16.Bridge
#print axioms TM16.Bridge.onlineIff
