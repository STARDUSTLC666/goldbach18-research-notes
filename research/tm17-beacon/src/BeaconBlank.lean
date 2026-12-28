import BeaconEscape
import Mathlib.Tactic.FinCases
/-! Every starting state on the blank tape has a live trajectory.
Nine states settle into an unchanged head-centered configuration, while
the other eight have pairwise distinct full configurations. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace TM17.Beacon.Boundary

theorem blankLive (s : State) : Live (blank s) := by
  have all : ∀ q : State, leftTargets q ∨ rightTargets q ∨ q=5 := by decide +kernel
  rcases all s with w|e|rfl
  · exact westLive w (fun _ _ => rfl)
  · exact eastLive e (fun _ _ => rfl)
  exact safeLive (Safe.f _ (fun _ _ _ _ _ _ f _ => by contradiction))

theorem blankNoHalt (s : State) : ¬Halts (blank s) := notHalt (blankLive s)

def Settles (s : State) :=
  s=0 ∨ s=1 ∨ s=3 ∨ s=4 ∨ s=9 ∨ s=10 ∨ s=13 ∨ s=14 ∨ s=15

def Distinct (x : Config 17) :=
  ∀ i j : ℕ, i<j → run machine x i≠run machine x j

private theorem zeroStep {s k : State} {d : Bool}
    (h : act machine s false=some (false,d,k)) :
    step machine (blank s)=some (blank k) := by
  rw [stepView]
  change (act machine s false).map _=_
  rw [h]
  simp [advanceView,blank]

private theorem stableStep {s : State} (h : Settles s) :
    ∃ k : State, run machine (blank s) 3=some (blank k) ∧
      step machine (blank k)=some (blank k) := by
  have a := zeroStep (s:=0) (k:=10) (d:=true) rfl
  have b := zeroStep (s:=1) (k:=1) (d:=true) rfl
  have d := zeroStep (s:=3) (k:=4) (d:=true) rfl
  have e := zeroStep (s:=4) (k:=4) (d:=true) rfl
  have j := zeroStep (s:=9) (k:=9) (d:=false) rfl
  have k := zeroStep (s:=10) (k:=3) (d:=true) rfl
  have n := zeroStep (s:=13) (k:=1) (d:=true) rfl
  have o := zeroStep (s:=14) (k:=15) (d:=false) rfl
  have p := zeroStep (s:=15) (k:=15) (d:=false) rfl
  have steps {u v w z : State}
      (aa : step machine (blank u)=some (blank v))
      (bb : step machine (blank v)=some (blank w))
      (cc : step machine (blank w)=some (blank z)) :
      run machine (blank u) 3=some (blank z) := by
    change ((step machine (blank u)).bind _).bind _=_
    rw [aa,Option.bind_some,bb,Option.bind_some,cc]
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,steps a k d,e⟩
  · exact ⟨_,steps b b b,b⟩
  · exact ⟨_,steps d e e,e⟩
  · exact ⟨_,steps e e e,e⟩
  · exact ⟨_,steps j j j,j⟩
  · exact ⟨_,steps k d e,e⟩
  · exact ⟨_,steps n b b,b⟩
  · exact ⟨_,steps o p p,p⟩
  exact ⟨_,steps p p p,p⟩

theorem fixed {s : State} (h : Settles s) :
    ∃ k : State, ∀ i : ℕ, run machine (blank s) (3+i)=some (blank k) := by
  obtain ⟨k,path,stable⟩ := stableStep h
  refine ⟨k,fun i => ?_⟩
  induction i with
  | zero => exact path
  | succ i ih =>
    change (run machine (blank s) (3+i)).bind _=_
    rw [ih,Option.bind_some,stable]

private theorem late {c : Config 17} {x : ℕ → Tape 17} {t : ℕ}
    (h : run machine c t=some (view (x 0)))
    (stepX : ∀ i, Go machine 1 (x i) (x (i+1)))
    (neq : ∀ i j, i<j → view (x i) ≠ view (x j)) :
    Distinct c := by
  have path (i : ℕ) : run machine c (t+i)=some (view (x i)) := by
    induction i with
    | zero => exact h
    | succ i ih =>
      change (run machine c (t+i)).bind _=_
      rw [ih,Option.bind_some]
      exact iterate_sound (stepX i)
  intro i j lt eq
  have same : run machine c (t+i)=run machine c (t+j) := by
    rw [Nat.add_comm t i,Nat.add_comm t j,run_add,run_add,eq]
  rw [path,path] at same
  exact neq i j lt (Option.some.inj same)

private def growing (i : ℕ) (r : Bits) : Tape 17 := ⟨6,[],false,one i r⟩
private def westMark (i : ℕ) : Tape 17 := ⟨9,[],false,zero i [true]⟩
private def eastMark (i : ℕ) (l : Bits) : Tape 17 := ⟨1,zero i (true::l),false,[]⟩

private theorem growDistinct {s : State} {t : ℕ} (r : Bits)
    (z : r[0]?.getD false=false) (h : Go machine t (vacant s) (growing 0 r)) :
    Distinct (blank s) := by
  rw [←view_vacant]
  apply late (x:=fun i => growing i r) (iterate_sound h) (fun _ => rfl)
  intro i j lt eq
  have same := congrArg (fun y : Config 17 => y.2 (.ofNat (i+1))) eq
  change (rep true i r)[i]?.getD false=(rep true j r)[i]?.getD false at same
  have f : (rep true j r)[i]?.getD false=true :=
    (read_rep _ _ _ _).mpr (.inl ⟨lt,rfl⟩)
  rw [←same,read_rep,Nat.sub_self,z] at f
  simp at f

private theorem markerShift (l : Bits) {i j : ℕ} (lt : i<j) :
    (rep false i (true::l))[i]?.getD false ≠ (rep false j (true::l))[i]?.getD false := by
  intro eq
  have f : (rep false i (true::l))[i]?.getD false=true :=
    (read_rep _ _ _ _).mpr (.inr ⟨le_rfl,by rw [Nat.sub_self];rfl⟩)
  rw [eq,read_rep] at f
  simp [Nat.not_le.mpr lt] at f

private theorem toWest : Distinct (blank 2) := by
  rw [←view_vacant]
  have h : Go machine 1 (vacant 2) (westMark 0) := rfl
  apply late (x:=westMark) (iterate_sound h) (fun _ => rfl)
  intro i j lt eq
  exact markerShift [] lt (congrArg (fun y : Config 17 => y.2 (.ofNat (i+1))) eq)

private theorem toEast {s : State} {t : ℕ} (l : Bits)
    (h : Go machine t (vacant s) (eastMark 0 l)) :
    Distinct (blank s) := by
  rw [←view_vacant]
  apply late (x:=fun i => eastMark i l) (iterate_sound h) (fun _ => rfl)
  intro i j lt eq
  exact markerShift l lt (congrArg (fun y : Config 17 => y.2 (.negSucc i)) eq)

theorem blankDistinct (s : State) : Distinct (blank s) ↔ ¬Settles s := by
  constructor
  · intro d h
    obtain ⟨k,g⟩ := fixed h
    exact d 3 4 (by decide) ((g 0).trans (g 1).symm)
  intro h
  have choices : s=2 ∨ s=5 ∨ s=6 ∨ s=7 ∨ s=8 ∨ s=11 ∨ s=12 ∨ s=16 := by
    unfold Settles at h
    fin_cases s <;> revert h <;> decide
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact toWest
  · exact growDistinct (t:=2) [false,false] rfl rfl
  · exact growDistinct (t:=0) [] rfl rfl
  · exact toEast (t:=6) [true,false] rfl
  · exact toEast (t:=4) [false] rfl
  · exact toEast (t:=3) [] rfl
  · exact growDistinct (t:=1) [false] rfl rfl
  exact toEast (t:=4) [false] rfl

end TM17.Beacon.Boundary
#print axioms TM17.Beacon.Boundary.blankLive
#print axioms TM17.Beacon.Boundary.blankNoHalt
#print axioms TM17.Beacon.Boundary.fixed
#print axioms TM17.Beacon.Boundary.blankDistinct
