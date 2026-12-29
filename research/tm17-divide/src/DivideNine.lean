import OnePass
import OrbitBase
/-! A nine-state binary divisibility machine with two marks.
Only K differs between the two polarities. All times are exact. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace TM17.DivideNine
open ColorCore OnePass Orbit
def color : Code := ⟨false,true,true,false,false,false⟩
def labels : Labels 9 := ⟨1,0,8,2,3,4,5,8,6,7,8⟩

def machine (want : Bool) : Machine 9
  | 0 => (some (false,false,7),some (false,true,0))
  | 1 => (some (false,true,8),some (false,true,1))
  | 2 => (some (false,true,2),some (true,false,7))
  | 3 => (some (false,false,3),some (false,false,4))
  | 4 => (some (true,false,5),some (true,false,4))
  | 5 => (some (false,true,6),some (true,true,1))
  | 6 => (some (true,true,2),some (true,true,6))
  | 7 => (some (true,false,3),some (true,true,0))
  | _ => if want then (some (false,false,1),none) else (none,some (true,false,1))

theorem rules (want : Bool) : Thin color labels (machine want) := by constructor <;> rfl

def input (n d : ℕ) : Config 9 :=
  (0, fun i => decide (i= -((d:ℤ)+1) ∨ i= -((n:ℤ)+2)))

variable {n d e t u : ℕ} {b : Bool}
def clock (n d : ℕ) := cost (d-1) (n-d-1)

theorem coords (e t : ℕ) :
    view (trial color labels e t [] [])=input (e+t+2) (e+1) := by
  apply Prod.ext
  · rfl
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [input,decide_eq_true_eq]
  cases i with
  | ofNat j =>
    rw [show Int.ofNat j=(j : ℤ) from rfl]
    cases j with
    | zero => exact iff_of_false (by change false=true → False;decide) (by omega)
    | succ j =>
      change ([] : Bits)[j]?.getD false=true ↔ _
      simp;omega
  | negSucc j =>
    change (zero (e+1) (one 1 (zero (t+1) (one 1 []))))[j]?.getD false=true ↔ _
    simp [zero,one,read_rep]
    omega

def decision (e t : ℕ) (l r : Bits) :=
  probe color labels (t%(e+1)) (e-t%(e+1)) t l r

theorem outputBit (e t : ℕ) (l r : Bits) :
    (decision e t l r).here=true ↔ e+1 ∣ e+t+2 := by
  rw [Split.hit]
  have bound := Nat.mod_lt t (by omega : 0<e+1)
  unfold decision
  generalize h : e-t%(e+1)=a
  cases a with
  | zero => exact iff_of_true rfl (by omega)
  | succ a => exact iff_of_false (by change false=true → False;decide) (by omega)

theorem outputCell (e t : ℕ) (l r : Bits) (b : Bool) :
    (decision e t l r).here=b ↔ (e+1 ∣ e+t+2 ↔ b=true) := by
  rw [←outputBit e t l r]
  cases b <;> cases (decision e t l r).here <;> decide

theorem stopsAt (h : (decision e t [] []).here=b) :
    step (machine b) (view (decision e t [] []))=none := by
  unfold decision at h ⊢
  generalize e-t%(e+1)=a at h ⊢
  cases b <;> cases a <;> first | rfl | contradiction

theorem cycleAt (h : (decision e t [] []).here≠b) :
    Go (machine b) 2 (decision e t [] []) (decision e t [] []) := by
  unfold decision at h ⊢
  generalize e-t%(e+1)=a at h ⊢
  cases b <;> cases a <;> first | rfl | exact (h rfl).elim

def Desired (n d : ℕ) (want : Bool) := (d∣n ↔ want=true)

theorem verdict (pos : 1≤d) (small : d<n) (b : Bool) :
    (Desired n d b → Stops (machine b) (input n d) (clock n d)) ∧
    (¬Desired n d b → Returns (machine b) (input n d) 2) := by
  obtain ⟨e,rfl⟩ : ∃ e,d=e+1 := ⟨d-1,by omega⟩
  obtain ⟨t,rfl⟩ : ∃ t,n=e+t+2 := ⟨n-e-2,by omega⟩
  rw [←coords e t,show clock (e+t+2) (e+1)=cost e t by
    unfold clock;rw [show e+1-1=e by omega,show e+t+2-(e+1)-1=t by omega]]
  have g := iterate_sound (runToK (rules b) e t [] [])
  constructor
  · intro same
    exact ⟨_,g,stopsAt ((outputCell e t [] [] b).mpr same)⟩
  intro opposite
  have ne : (decision e t [] []).here≠b :=
    fun same => opposite ((outputCell e t [] [] b).mp same)
  exact fromCycle g (iterate_sound (cycleAt ne))

theorem exactTime (pos : 1≤d) (small : d<n) :
    Stops (machine b) (input n d) u ↔ Desired n d b ∧ u=clock n d := by
  obtain ⟨yes,no⟩ := verdict pos small b
  constructor
  · intro a
    by_cases h : Desired n d b
    · exact ⟨h,unique a (yes h)⟩
    exact (exclusive ⟨2,by decide,no h⟩ a).elim
  rintro ⟨ok,rfl⟩
  exact yes ok

theorem opposite (pos : 1≤d) (small : d<n) :
    Repeats (machine b) (input n d) ↔ ¬Desired n d b := by
  obtain ⟨yes,no⟩ := verdict pos small b
  exact ⟨fun rep ok => exclusive rep (yes ok),fun bad => ⟨2,by decide,no bad⟩⟩

theorem divides (pos : 1≤d) (small : d<n) :
    (∃ u, Stops (machine true) (input n d) u) ↔ d∣n := by
  simp [exactTime pos small,Desired]

theorem notDivides (pos : 1≤d) (small : d<n) :
    (∃ u, Stops (machine false) (input n d) u) ↔ ¬d∣n := by
  simp [exactTime pos small,Desired]

theorem prime (n : ℕ) : n.Prime ↔
    2≤n ∧ ∀ d, 2≤d → d<n → ∃ u, Stops (machine false) (input n d) u := by
  rw [Nat.prime_def_lt']
  exact and_congr_right (fun _ => forall_congr' (fun d => imp_congr_right (fun hd =>
    imp_congr_right (fun small => (notDivides (by omega : 1≤d) small).symm))))

end TM17.DivideNine
#print axioms TM17.DivideNine.exactTime
#print axioms TM17.DivideNine.opposite
#print axioms TM17.DivideNine.divides
#print axioms TM17.DivideNine.notDivides
#print axioms TM17.DivideNine.prime
