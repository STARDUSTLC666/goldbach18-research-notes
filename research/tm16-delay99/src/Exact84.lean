import Delay84
import Lower84
/-! Earliest safe time for the specified class of two-probe tests,
and a readout based only on counting the first four occurrences. -/
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 8000000
namespace TM16.Bridge
open ZeroStart S

def twoBits (s : S) (a b : Bool) : Bool := decide (s=Q ∧ a=true ∧ b=false)
theorem twoSpec (x : Frame) : test 0 (fun _ => 2) twoBits x=true ↔ delay_signal x := by
  simp [test,twoBits,delay_signal]

def gate (d : ℕ) (i : ℤ) (next : Bool → ℤ) (f : S → Bool → Bool → Bool) :=
  (-866 ≤ i) ∧ (∀ b, -866 ≤ next b) ∧
  (∀ n : ℕ,868 ≤ n → test i next f (output n)=true) ∧
  (∀ t x, d ≤ t → trace t=some x → (∀ j,j≤t → ¬Event j) → test i next f x=false)

theorem at84 : gate 84 0 (fun _ => 2) twoBits := by
  refine ⟨by decide,fun _ => by change (-866:ℤ) ≤ 2; decide,?_,?_⟩
  · exact fun n a => (twoSpec _).mpr (relax (threeSuffice (n:=n) (by omega)))
  intro t x lo e prior
  by_contra! b
  have u : Two t := ⟨x,e,(twoSpec _).mp (by simpa using b)⟩
  classical
  have ex : ∃ i, 84 ≤ i ∧ Two i := ⟨t,lo,u⟩
  have m := Nat.find_spec ex
  have le := Nat.find_min' ex (show 84 ≤ t ∧ Two t from ⟨lo,u⟩)
  have v : FirstTwo (Nat.find ex) :=
    ⟨m.1,m.2,fun j a c w => Nat.find_min ex c ⟨a,w⟩⟩
  exact prior _ le (delayFirst v).1

theorem optimum : IsLeast {d : ℕ | ∃ i next f, gate d i next f} 84 := by
  refine ⟨⟨_,_,_,at84⟩,?_⟩
  rintro d ⟨i,next,f,l,r,read,ok⟩
  by_contra! h
  obtain ⟨t,x,lo,e,b,u⟩ := lower_localTwoFail (n:=868) (by decide) i next f l (r _)
    (read 868 le_rfl)
  rw [ok t x (by omega) e b] at u
  contradiction

def earlyRead (t : ℕ) : Bool :=
  ((iter (tick prog) (seed D) t).map delay_alarm).getD false

theorem earlyView (t : ℕ) : Two t ↔ earlyRead t=true := by
  unfold Two earlyRead trace
  change (∃ x, iter step (startAt D) t=some x ∧ delay_signal x) ↔ _
  rw [←atStart,iterView]
  cases iter (tick prog) (seed D) t with
  | none => simp
  | some z => simp [delay_signalView]

theorem earlyTable : ∀ i : Fin 84, earlyRead i.val = decide
    (i.val=11 ∨ i.val=24 ∨ i.val=83) := by decide +kernel

theorem firstThree (t : ℕ) (h : t<84) : Two t ↔ t=11 ∨ t=24 ∨ t=83 := by
  have u : earlyRead t=decide (t=11 ∨ t=24 ∨ t=83) := earlyTable ⟨t,h⟩
  rw [earlyView,u,decide_eq_true_eq]

def fourOrMore (t : ℕ) :=
  Two t ∧ ∃ a b c : ℕ, a<b ∧ b<c ∧ c<t ∧ Two a ∧ Two b ∧ Two c

theorem countFour (t : ℕ) : fourOrMore t ↔ 84 ≤ t ∧ Two t := by
  constructor
  · rintro ⟨u,a,b,c,ab,bc,ct,ea,eb,ec⟩
    refine ⟨?_,u⟩
    by_contra! no
    have i := (firstThree a (by omega)).mp ea
    have j := (firstThree b (by omega)).mp eb
    have k := (firstThree c (by omega)).mp ec
    have r := (firstThree t no).mp u
    omega
  · rintro ⟨lo,u⟩
    exact ⟨u,11,24,83,by decide,by decide,by omega,
      (firstThree _ (by decide)).mpr (by decide),
      (firstThree _ (by decide)).mpr (by decide),
      (firstThree _ (by decide)).mpr (by decide)⟩

theorem fourthGoal :
    ((∃ t, fourOrMore t) ↔ ∃ n, BadEven n) ∧
    (∀ t, fourOrMore t → ∃ n, BadEven n ∧ n ≤ 2*t+4) := by
  simp only [countFour]
  exact ⟨delayedGoal.1,fun t h => delayedGoal.2 t h.1 h.2⟩

theorem fourthFirst (t : ℕ) :
    (fourOrMore t ∧ ∀ j,j<t → ¬fourOrMore j) ↔ First t := by
  rw [←sameFirst]
  simp only [countFour,FirstTwo]
  constructor
  · rintro ⟨⟨lo,u⟩,p⟩
    exact ⟨lo,u,fun j a b v => p j b ⟨a,v⟩⟩
  · rintro ⟨lo,u,p⟩
    exact ⟨⟨lo,u⟩,fun j a v => p j v.1 a v.2⟩
end TM16.Bridge
#print axioms TM16.Bridge.optimum
#print axioms TM16.Bridge.firstThree
#print axioms TM16.Bridge.fourthGoal
#print axioms TM16.Bridge.fourthFirst
