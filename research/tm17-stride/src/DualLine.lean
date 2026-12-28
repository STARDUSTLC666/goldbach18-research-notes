import DualFirst
/-! # The first J0 visit from any point in a row

This 17-state argument uses the free slot as an observation point.
A run with J0 left undefined is a common prefix for every possible
filling. A row ends at the first available prime pair or at E1.
Nothing is assumed about the behavior of J0 after it is reached.
-/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace TM17.Dual

/-- Decompositions remaining when the current right argument is q. -/
def Candidate (p q a b : ℕ) : Prop :=
  a.Prime ∧ b.Prime ∧ a+b=p+q ∧ q≤b

def Available (p q : ℕ) : Prop := ∃ a b, Candidate p q a b

def LeastPair (p q a b : ℕ) : Prop :=
  Candidate p q a b ∧ ∀ i j, Candidate p q i j → b≤j

/-- A first visit to either J or Q while reading zero, with full tape and time. -/
structure FirstSlot (o : Hole) (x : Config 17) (t : ℕ) (y : Config 17) : Prop where
  path : run (table o) x t=some y
  here : atSlot y
  clear : ∀ i, i<t → ∀ z, run (table o) x i=some z → ¬atSlot z

/-- The halt configuration E1, with the original total s. -/
def terminal (s : ℕ) : Config 17 :=
  (4,fun i : ℤ => decide (i= -1 ∨ i=0 ∨ (2≤i ∧ i≤(s:ℤ)+1)))

/-- Moves up to and including arrival at the first J0 or E1.
The value at left argument zero is unused. -/
def lineTime : ℕ → ℕ → ℕ
  | 0,_ => 0
  | 1,_ => 1
  | p+2,q =>
    if (p+2).Prime ∧ q.Prime then successTime (p+2) q
    else dropTime (p+2) q + lineTime (p+1) (q+1)

variable {o : Hole} {p q a b i j t u : ℕ} {x y z : Config 17}

theorem terminalStop (o : Hole) (s : ℕ) : step (table o) (terminal s)=none := by
  have bit : (terminal s).2 0=true := by apply decide_eq_true;omega
  unfold step
  rw [bit]
  rfl

theorem atBoundary (o : Hole) (q : ℕ) :
    run (table o) (pair' 1 q) 1=some (terminal (1+q)) := by
  have bit : (pair' 1 q).2 0=false := by apply decide_eq_false;omega
  change step (table o) (pair' 1 q)=_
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

theorem lineTime_pos (hp : 1≤p) (q : ℕ) : 0<lineTime p q := by
  match p with
  | 0 => omega
  | 1 => exact Nat.zero_lt_one
  | k+2 =>
    rw [lineTime]
    split
    · unfold successTime;omega
    · unfold dropTime
      split <;> simp only [rightTime,leftTime] <;> omega

theorem FirstSlot.unique (h : FirstSlot o x t y) (g : FirstSlot o x u z) : t=u ∧ y=z := by
  rcases lt_trichotomy t u with less|eq|more
  · exact (g.clear t less y h.path h.here).elim
  · subst u
    exact ⟨rfl,Option.some.inj (h.path.symm.trans g.path)⟩
  · exact (h.clear u more z g.path g.here).elim

theorem LeastPair.unique (h : LeastPair p q a b) (g : LeastPair p q i j) :
    a=i ∧ b=j := by
  have eq := le_antisymm (h.2 i j g.1) (g.2 a b h.1)
  have := h.1.2.2.1
  have := g.1.2.2.1
  omega

private theorem sameCandidates (bad : ¬((p+2).Prime ∧ q.Prime)) :
    Candidate (p+2) q a b ↔ Candidate (p+1) (q+1) a b := by
  constructor
  · rintro ⟨ha,hb,sum,le⟩
    have neq : q≠b := by
      intro e
      exact bad ⟨by rwa [show p+2=a by omega],by rwa [e]⟩
    exact ⟨ha,hb,by omega,by omega⟩
  · rintro ⟨ha,hb,sum,le⟩
    exact ⟨ha,hb,by omega,by omega⟩

private theorem scanNone (hp : 1≤p) (hq : 2≤q) :
    (∃ a b, LeastPair p q a b ∧
      run (table idle) (pair' p q) (lineTime p q)=some (signal a b)) ∨
    (¬Available p q ∧ run (table idle) (pair' p q) (lineTime p q)=some (terminal (p+q))) := by
  induction p using Nat.strong_induction_on generalizing q with
  | ind p ih =>
    match p with
    | 0 => omega
    | 1 =>
      refine .inr ⟨?_,atBoundary idle q⟩
      rintro ⟨a,b,ha,_,sum,le⟩
      have := ha.two_le
      omega
    | k+2 =>
      rw [lineTime]
      by_cases good : (k+2).Prime ∧ q.Prime
      · rw [ite_eq_left good]
        exact .inl ⟨k+2,q,⟨⟨good.1,good.2,rfl,le_rfl⟩,fun _ _ c => c.2.2.2⟩,
          doublePrime idle good.1 good.2⟩
      have stepDown := (noSignal idle (by omega : 2≤k+2) hq good).1
      rw [ite_eq_right good,run_add,stepDown]
      rcases ih (k+1) (by omega) (by omega) (by omega : 2≤q+1) with
        ⟨a,b,winner,path⟩ | ⟨absent,path⟩
      · exact .inl ⟨a,b,⟨(sameCandidates good).mpr winner.1,fun i j c =>
          winner.2 i j ((sameCandidates good).mp c)⟩,path⟩
      · rw [show k+2+q=k+1+(q+1) by omega]
        refine .inr ⟨?_,path⟩
        rintro ⟨a,b,c⟩
        exact absent ⟨a,b,(sameCandidates good).mp c⟩

/-- A row lacking any remaining prime pair ends at E1 without ever
visiting J0, including at and after its final time. -/
structure Exhausted (o : Hole) (p q : ℕ) : Prop where
  path : run (table o) (pair' p q) (lineTime p q)=some (terminal (p+q))
  stop : step (table o) (terminal (p+q))=none
  never : ∀ i c, run (table o) (pair' p q) i=some c → ¬atSlot c

theorem lineAlternative (o : Hole) (hp : 1≤p) (hq : 2≤q) :
    (∃ a b, LeastPair p q a b ∧ FirstSlot o (pair' p q) (lineTime p q) (signal a b)) ∨
    (¬Available p q ∧ Exhausted o p q) := by
  rcases scanNone hp hq with ⟨a,b,win,g⟩ | ⟨absent,g⟩
  · exact .inl ⟨a,b,win,⟨(independence o g le_rfl).trans g,⟨Or.inl rfl,signalRead a b⟩,
      fun _ lt _ h => avoids o g lt h⟩⟩
  have path := (independence o g le_rfl).trans g
  refine .inr ⟨absent,path,terminalStop o _,?_⟩
  intro i c h
  rcases lt_trichotomy i (lineTime p q) with lt|eq|gt
  · exact avoids o g lt h
  · rw [eq,path] at h
    rw [←Option.some.inj h]
    exact fun obs => (by decide : ¬((4:Fin 17)=9 ∨ (4:Fin 17)=16)) obs.1
  · rw [show i=lineTime p q+(1+(i-lineTime p q-1)) by omega,run_add,path] at h
    change run (table o) (terminal (p+q)) (1+(i-lineTime p q-1))=some c at h
    rw [run_add] at h
    change (step (table o) (terminal (p+q))).bind _=some c at h
    rw [terminalStop] at h
    contradiction

theorem visitIff (o : Hole) (hp : 1≤p) (hq : 2≤q) :
    (∃ c, reaches (table o) (pair' p q) c ∧ atSlot c) ↔ Available p q := by
  rcases lineAlternative o hp hq with ⟨a,b,win,g⟩ | ⟨absent,g⟩
  · exact iff_of_true ⟨_,⟨_,lineTime_pos hp q,g.path⟩,g.here⟩ ⟨a,b,win.1⟩
  · refine iff_of_false ?_ absent
    rintro ⟨c,⟨i,_,h⟩,obs⟩
    exact g.never i c h obs

theorem firstSlotIff (o : Hole) (hp : 1≤p) (hq : 2≤q) (t : ℕ) (c : Config 17) :
    FirstSlot o (pair' p q) t c ↔
      t=lineTime p q ∧ ∃ a b, LeastPair p q a b ∧ c=signal a b := by
  rcases lineAlternative o hp hq with ⟨a,b,win,g⟩ | ⟨absent,g⟩
  · constructor
    · intro f
      exact ⟨(f.unique g).1,a,b,win,(f.unique g).2⟩
    · rintro ⟨rfl,i,j,minimal,rfl⟩
      obtain ⟨rfl,rfl⟩ := win.unique minimal
      exact g
  · refine iff_of_false (fun h => g.never _ _ h.path h.here) ?_
    rintro ⟨_,a,b,winner,_⟩
    exact absent ⟨a,b,winner.1⟩

theorem exhaustedIff (o : Hole) (hp : 1≤p) (hq : 2≤q) :
    Exhausted o p q ↔ ¬Available p q := by
  rcases lineAlternative o hp hq with ⟨a,b,win,g⟩ | ⟨absent,g⟩
  · exact iff_of_false (fun h => h.never _ _ g.path g.here)
      (fun h => h ⟨a,b,win.1⟩)
  · exact iff_of_true g absent

end TM17.Dual
#print axioms TM17.Dual.lineTime_pos
#print axioms TM17.Dual.atBoundary
#print axioms TM17.Dual.lineAlternative
#print axioms TM17.Dual.visitIff
#print axioms TM17.Dual.firstSlotIff
#print axioms TM17.Dual.exhaustedIff
