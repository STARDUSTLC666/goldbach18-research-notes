import NextLine
/-! Two initial marks and one run. The first target row is eight.
Rows four and six have explicit decompositions. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
namespace TM17.Next

def seed : Tape 17 :=
  R 14 [false,false,false,false,true,false,false,true,false,false] (zero 5 [])

def duoInit : Config 17 := (14, fun i => decide (i= -8 ∨ i= -5))

theorem input : view seed=duoInit := by
  refine Prod.ext rfl ?_
  funext i
  cases i with
  | ofNat j =>
    cases j with
    | zero => rfl
    | succ j => exact allZero_zero 4 allZero_nil j
  | negSucc j =>
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
    | j+10 =>
      change seed.left[j+10]?.getD false=_
      rw [List.getElem?_eq_none (by simp [seed,R])]
      rfl

theorem seedSteps : Go machine 211 seed (lane 8 []) := by
  unfold Go
  decide +kernel

theorem duoBoot : run machine duoInit 211=some (view (lane 8 [])) := by
  rw [←input]
  exact iterate_sound seedSteps

/-- Any finite seed with a blank right half and a proved path
to an even row. Earlier even rows require explicit decompositions. -/
structure Track where
  init : Config 17
  base : ℕ
  cost : ℕ
  west : ℕ
  launch : run machine init cost=some (view (lane base []))
  large : 6≤base ∧ 2∣base
  leftBlank : ∀ i, west≤i → init.2 (.negSucc i)=false
  rightBlank : ∀ i : ℕ, 0<i → init.2 (i:ℤ)=false
  below : ∀ n, 4≤n → Even n → n<base → Has n

def duo : Track where
  init := duoInit
  base := 8
  cost := 211
  west := 8
  launch := duoBoot
  large := by decide
  leftBlank := by intro i hi;simp [duoInit];omega
  rightBlank := by intro i hi;simp [duoInit]
  below := by
    rintro n lo ⟨k,h⟩ hi
    by_cases e : n=4
    · exact ⟨2,2,by decide,by decide,by omega⟩
    exact ⟨3,3,by decide,by decide,by omega⟩

def rowAt (s : Track) (k : ℕ) := s.base+2*k

theorem stage (s : Track) {k : ℕ} (past : ∀ j<k, Has (rowAt s j)) :
    ∃ t, s.cost+k≤t ∧ run machine s.init t=some (view (lane (rowAt s k) [])) := by
  obtain ⟨t,le,h⟩ := reachLane s.large.1 s.large.2 past
  refine ⟨s.cost+t,by omega,?_⟩
  rw [run_add,s.launch]
  exact h

theorem noStop (c : Config 17) : step machine c≠none := by
  have h := total c.1 (c.2 0)
  intro dead
  unfold step at dead
  apply h
  exact Option.map_eq_none_iff.mp dead

theorem blankRun (t : ℕ) :
    run machine (blank 14) t=some (view (L 14 [] (one t []))) ∧
    run machine (blank 0) t=some (view (R 0 (one t []) [])) := by
  induction t with
  | zero =>
    exact ⟨congrArg some (view_vacant 14).symm,congrArg some (view_vacant 0).symm⟩
  | succ t ih =>
    rw [run_add,run_add machine (blank 0),ih.1,ih.2]
    exact ⟨iterate_sound (show Go machine 1 (L 14 [] (one t [])) (L 14 [] (one (t+1) [])) from rfl),
      iterate_sound (show Go machine 1 (R 0 (one t []) []) (R 0 (one (t+1) []) []) from rfl)⟩

end TM17.Next
#print axioms TM17.Next.input
#print axioms TM17.Next.duoBoot
#print axioms TM17.Next.stage
#print axioms TM17.Next.blankRun
#print axioms TM17.Next.noStop
