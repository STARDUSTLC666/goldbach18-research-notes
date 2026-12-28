import StrideDrop
/-! # Odd pairs with a single observing instruction
Adapted from Dual17 by STARDUSTLC666 under Apache-2.0.
-/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace TM17.Stride
open Dual (Slot pair' terminal signal successTime signalRead dropTime Candidate
  Available LeastPair)

/-- A first visit to J0. The Q0 instruction now performs the second write. -/
structure FirstSlot (o : Slot) (x : Config 17) (t : ℕ) (y : Config 17) : Prop where
  path : run (board o) x t=some y
  here : atSlot y
  clear : ∀ i, i<t → ∀ z, run (board o) x i=some z → ¬atSlot z

/-- On odd remaining left and right arguments, time to the first J0 or E1. -/
def lineTime : ℕ → ℕ → ℕ
  | 0,_ => 0
  | 1,_ => 1
  | 2,_ => 0
  | p+3,q =>
    if (p+3).Prime ∧ q.Prime then successTime (p+3) q
    else dropTime (p+3) q + 1 + lineTime (p+1) (q+2)

variable {o : Slot} {p q a b i j t u : ℕ} {x y z : Config 17}

theorem terminalStop (o : Slot) (s : ℕ) : step (board o) (terminal s)=none := by
  have bit : (terminal s).2 0=true := by apply decide_eq_true;omega
  unfold step
  rw [bit]
  rfl

theorem atBoundary (o : Slot) (q : ℕ) :
    run (board o) (pair' 1 q) 1=some (terminal (1+q)) := by
  have bit : (pair' 1 q).2 0=false := by apply decide_eq_false;omega
  change step (board o) (pair' 1 q)=_
  unfold step
  rw [bit]
  change some ((4:Fin 17),fun i : ℤ =>
    if i+(-1)=0 then false else (pair' 1 q).2 (i+(-1)))=_
  apply congrArg some
  refine Prod.ext rfl ?_
  funext k
  change (if k+(-1)=0 then false else (pair' 1 q).2 (k+(-1)))=(terminal (1+q)).2 k
  simp only [pair',terminal]
  split
  · symm;apply decide_eq_false;omega
  rw [decide_eq_decide]
  omega

theorem lineTime_pos (hp : p%2=1) (q : ℕ) : 0<lineTime p q := by
  match p with
  | 0 | 2 => omega
  | 1 => exact Nat.zero_lt_one
  | k+3 =>
    rw [lineTime]
    split
    · unfold successTime;omega
    · omega

theorem FirstSlot.unique (h : FirstSlot o x t y) (g : FirstSlot o x u z) : t=u ∧ y=z := by
  rcases lt_trichotomy t u with less|eq|more
  · exact (g.clear t less y h.path h.here).elim
  · subst u
    exact ⟨rfl,Option.some.inj (h.path.symm.trans g.path)⟩
  · exact (h.clear u more z g.path g.here).elim

theorem skipEven (hq : 3≤q) (oddq : q%2=1) : ¬(q+1).Prime := by
  intro h
  exact (Nat.prime_def_lt'.mp h).2 2 (by omega) (by omega)
    (Nat.dvd_iff_mod_eq_zero.mpr (by omega))

private theorem sameCandidates (hq : 3≤q) (oddq : q%2=1)
    (bad : ¬((p+3).Prime ∧ q.Prime)) :
    Candidate (p+3) q a b ↔ Candidate (p+1) (q+2) a b := by
  constructor
  · rintro ⟨ha,hb,sum,le⟩
    have neq : q≠b := by
      intro e
      exact bad ⟨by rwa [show p+3=a by omega],by rwa [e]⟩
    have skip : b≠q+1 := fun e => skipEven hq oddq (e ▸ hb)
    exact ⟨ha,hb,by omega,by omega⟩
  · rintro ⟨ha,hb,sum,le⟩
    exact ⟨ha,hb,by omega,by omega⟩

private theorem scanNone (hp : p%2=1) (hq : 3≤q) (oddq : q%2=1) :
    (∃ a b, LeastPair p q a b ∧
      run (board none) (pair' p q) (lineTime p q)=some (signal a b)) ∨
    (¬Available p q ∧ run (board none) (pair' p q) (lineTime p q)=some (terminal (p+q))) := by
  induction p using Nat.strong_induction_on generalizing q with
  | ind p ih =>
    match p with
    | 0 | 2 => omega
    | 1 =>
      refine .inr ⟨?_,atBoundary none q⟩
      rintro ⟨a,b,ha,_,sum,le⟩
      have := ha.two_le
      omega
    | k+3 =>
      rw [lineTime]
      by_cases good : (k+3).Prime ∧ q.Prime
      · rw [ite_eq_left good]
        exact .inl ⟨k+3,q,⟨⟨good.1,good.2,rfl,le_rfl⟩,fun _ _ c => c.2.2.2⟩,
          doublePrime none good.1 good.2⟩
      have stepDown := reject none (by omega : 3≤k+3) (by omega : 2≤q) good
      rw [ite_eq_right good,run_add,stepDown]
      rcases ih (k+1) (by omega) (by omega) (by omega : 3≤q+2) (by omega) with
        ⟨a,b,winner,path⟩ | ⟨absent,path⟩
      · exact .inl ⟨a,b,⟨(sameCandidates hq oddq good).mpr winner.1,fun i j c =>
          winner.2 i j ((sameCandidates hq oddq good).mp c)⟩,path⟩
      · rw [show k+3+q=k+1+(q+2) by omega]
        refine .inr ⟨?_,path⟩
        rintro ⟨a,b,c⟩
        exact absent ⟨a,b,(sameCandidates hq oddq good).mp c⟩

/-- A row lacking any remaining prime pair ends at E1 without ever
visiting J0, including at and after its final time. -/
structure Exhausted (o : Slot) (p q : ℕ) : Prop where
  path : run (board o) (pair' p q) (lineTime p q)=some (terminal (p+q))
  stop : step (board o) (terminal (p+q))=none
  never : ∀ i c, run (board o) (pair' p q) i=some c → ¬atSlot c

theorem lineAlternative (o : Slot) (hp : p%2=1) (hq : 3≤q) (oddq : q%2=1) :
    (∃ a b, LeastPair p q a b ∧ FirstSlot o (pair' p q) (lineTime p q) (signal a b)) ∨
    (¬Available p q ∧ Exhausted o p q) := by
  rcases scanNone hp hq oddq with ⟨a,b,win,g⟩ | ⟨absent,g⟩
  · exact .inl ⟨a,b,win,⟨(independence o g le_rfl).trans g,⟨rfl,signalRead a b⟩,
      fun _ lt _ h => avoids o g lt h⟩⟩
  have path := (independence o g le_rfl).trans g
  refine .inr ⟨absent,path,terminalStop o _,?_⟩
  intro i c h
  rcases lt_trichotomy i (lineTime p q) with lt|eq|gt
  · exact avoids o g lt h
  · rw [eq,path] at h
    rw [←Option.some.inj h]
    exact fun obs => (by decide : ¬((4:Fin 17)=9)) obs.1
  · rw [show i=lineTime p q+(1+(i-lineTime p q-1)) by omega,run_add,path] at h
    change run (board o) (terminal (p+q)) (1+(i-lineTime p q-1))=some c at h
    rw [run_add] at h
    change (step (board o) (terminal (p+q))).bind _=some c at h
    rw [terminalStop] at h
    contradiction

theorem visitIff (o : Slot) (hp : p%2=1) (hq : 3≤q) (oddq : q%2=1) :
    (∃ c, reaches (board o) (pair' p q) c ∧ atSlot c) ↔ Available p q := by
  rcases lineAlternative o hp hq oddq with ⟨a,b,win,g⟩ | ⟨absent,g⟩
  · exact iff_of_true ⟨_,⟨_,lineTime_pos hp q,g.path⟩,g.here⟩ ⟨a,b,win.1⟩
  · refine iff_of_false ?_ absent
    rintro ⟨c,⟨i,_,h⟩,obs⟩
    exact g.never i c h obs

theorem firstSlotIff (o : Slot) (hp : p%2=1) (hq : 3≤q) (oddq : q%2=1) (t : ℕ) (c : Config 17) :
    FirstSlot o (pair' p q) t c ↔
      t=lineTime p q ∧ ∃ a b, LeastPair p q a b ∧ c=signal a b := by
  rcases lineAlternative o hp hq oddq with ⟨a,b,win,g⟩ | ⟨absent,g⟩
  · constructor
    · intro f
      exact ⟨(f.unique g).1,a,b,win,(f.unique g).2⟩
    · rintro ⟨rfl,i,j,minimal,rfl⟩
      obtain ⟨rfl,rfl⟩ := Dual.LeastPair.unique win minimal
      exact g
  · refine iff_of_false (fun h => g.never _ _ h.path h.here) ?_
    rintro ⟨_,a,b,winner,_⟩
    exact absent ⟨a,b,winner.1⟩

theorem exhaustedIff (o : Slot) (hp : p%2=1) (hq : 3≤q) (oddq : q%2=1) :
    Exhausted o p q ↔ ¬Available p q := by
  rcases lineAlternative o hp hq oddq with ⟨a,b,win,g⟩ | ⟨absent,g⟩
  · exact iff_of_false (fun h => h.never _ _ g.path g.here)
      (fun h => h ⟨a,b,win.1⟩)
  · exact iff_of_true g absent

end TM17.Stride
#print axioms TM17.Stride.lineAlternative
#print axioms TM17.Stride.visitIff
#print axioms TM17.Stride.firstSlotIff
#print axioms TM17.Stride.exhaustedIff
