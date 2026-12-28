import ShuttleGuard
/-! For each preset row, the first local observation decides the
existence of a Goldbach partition. No halting instruction or blank
initialization is asserted. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace TM17.Shuttle
variable {p q n : ℕ} {l r : Bits}

def Has (n : ℕ) : Prop := ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b=n
def Remaining (p q : ℕ) : Prop := ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b=p+q ∧ q≤b

theorem remove (hp : 2≤p) (bad : ¬(p.Prime ∧ q.Prime)) :
    Remaining p q ↔ Remaining (p-1) (q+1) := by
  constructor
  · rintro ⟨a,b,ha,hb,e,le⟩
    refine ⟨a,b,ha,hb,by omega,?_⟩
    by_contra! low
    exact bad ⟨(show a=p by omega) ▸ ha,(show b=q by omega) ▸ hb⟩
  · rintro ⟨a,b,ha,hb,e,le⟩
    exact ⟨a,b,ha,hb,by omega,by omega⟩

theorem reportMark (p q : ℕ) (l r : Bits) : readout (view (report p q l r))=some true := rfl

theorem stalledMark (q : ℕ) (l r : Bits) : readout (view (pair 1 q l r))=some false := rfl

theorem stalled (q : ℕ) (l r : Bits) :
    Go table 2 (pair 1 q l r) (pair 1 q l r) := rfl

/-- At the three-cell report, the adjacent observer is still silent.
One ordinary transition later it gives the same answer. -/
def Delayed (y : Tape 17) (b : Bool) :=
  adjacent (view y)=none ∧ (step table (view y)).bind adjacent=some b

theorem reportDelay (p q : ℕ) (l r : Bits) : Delayed (report p q l r) true :=
  ⟨rfl,rfl⟩

theorem stalledDelay (q : ℕ) (l r : Bits) : Delayed (pair 1 q l r) false :=
  ⟨rfl,rfl⟩

theorem resolve (hp : 1≤p) (hq : 2≤q) (l r : Bits) :
    ∃ t y b, Track t (pair p q l r) y ∧ readout (view y)=some b ∧ Delayed y b ∧
      (b=true ↔ Remaining p q) := by
  induction p using Nat.strong_induction_on generalizing q with
  | ind p ih =>
    by_cases endHere : p=1
    · subst p
      refine ⟨0,_,false,rfl,stalledMark q l r,stalledDelay q l r,?_⟩
      constructor
      · intro h;contradiction
      · rintro ⟨a,b,ha,hb,e,le⟩
        have := ha.two_le
        omega
    by_cases good : p.Prime ∧ q.Prime
    · refine ⟨_,_,true,doublePrime good.1 good.2 l r,reportMark _ _ _ _,reportDelay _ _ _ _,?_⟩
      exact ⟨fun _ => ⟨p,q,good.1,good.2,rfl,le_rfl⟩,fun _ => rfl⟩
    obtain ⟨t,_,move⟩ := reject (by omega) hq good l r
    obtain ⟨k,y,b,path,out,lag,spec⟩ := ih (p-1) (by omega) (q:=q+1) (by omega) (by omega)
    exact ⟨_,y,b,move.plus path,out,lag,spec.trans (remove (by omega) good).symm⟩

/-- Undefined after a machine halt would also yield none. This particular
table has a defined transition at every state and symbol. -/
def observed (x : Config 17) (t : ℕ) : Option Bool :=
  (run table x t).bind readout

def First (x : Config 17) (t : ℕ) (b : Bool) : Prop :=
  observed x t=some b ∧ ∀ s, s<t → observed x s=none

theorem firstUnique {x : Config 17} {t u : ℕ} {a b : Bool}
    (f : First x t a) (g : First x u b) : t=u ∧ a=b := by
  have le : t≤u := by
    by_contra! h
    have e := f.2 u h
    rw [g.1] at e
    contradiction
  have ge : u≤t := by
    by_contra! h
    have e := g.2 t h
    rw [f.1] at e
    contradiction
  obtain rfl := Nat.le_antisymm le ge
  exact ⟨rfl,Option.some.inj (f.1.symm.trans g.1)⟩

theorem Track.first {x y : Tape 17} {t : ℕ} {b : Bool}
    (g : Track t x y) (out : readout (view y)=some b) : First (view x) t b := by
  constructor
  · unfold observed
    rw [iterate_sound g.run,Option.bind_some]
    exact out
  intro s h
  obtain ⟨z,path,clear,_⟩ := g.earlier h
  unfold observed
  rw [path,Option.bind_some]
  exact clear

def seenTwo (x : Config 17) (t : ℕ) : Option Bool := (run table x t).bind adjacent

def FirstTwo (x : Config 17) (t : ℕ) (b : Bool) : Prop :=
  seenTwo x t=some b ∧ ∀ s, s<t → seenTwo x s=none

theorem firstTwoUnique {x : Config 17} {t u : ℕ} {a b : Bool}
    (f : FirstTwo x t a) (g : FirstTwo x u b) : t=u ∧ a=b := by
  rcases lt_trichotomy t u with h|h|h
  · have e := g.2 t h
    rw [f.1] at e
    contradiction
  · subst u
    exact ⟨rfl,Option.some.inj (f.1.symm.trans g.1)⟩
  · have e := f.2 u h
    rw [g.1] at e
    contradiction

theorem Track.firstTwo {x y : Tape 17} {t : ℕ} {b : Bool}
    (g : Track t x y) (lag : Delayed y b) : FirstTwo (view x) (t+1) b := by
  constructor
  · change ((TM17.run table (view x) t).bind (step table)).bind adjacent=some b
    rw [iterate_sound g.run,Option.bind_some]
    exact lag.2
  intro s h
  unfold seenTwo
  by_cases e : s=t
  · rw [e,iterate_sound g.run,Option.bind_some]
    exact lag.1
  obtain ⟨z,path,_,clear⟩ := g.earlier (show s<t by omega)
  rw [path,Option.bind_some]
  exact clear

def row (n : ℕ) (l r : Bits) := view (pair (n-2) 2 l r)

theorem jointRow (hn : 4≤n) (l r : Bits) :
    ∃ t b, First (row n l r) t b ∧ FirstTwo (row n l r) (t+1) b ∧ (b=true ↔ Has n) := by
  obtain ⟨t,y,b,g,out,lag,e⟩ := resolve (p:=n-2) (q:=2) (by omega) (by decide) l r
  refine ⟨t,b,g.first out,g.firstTwo lag,e.trans ?_⟩
  constructor
  · rintro ⟨a,b,ha,hb,eq,_⟩
    exact ⟨a,b,ha,hb,by omega⟩
  · rintro ⟨a,b,ha,hb,eq⟩
    exact ⟨a,b,ha,hb,by omega,hb.two_le⟩

theorem decideRow (hn : 4≤n) (l r : Bits) :
    ∃ t b, First (row n l r) t b ∧ (b=true ↔ Has n) := by
  obtain ⟨t,b,h,_,spec⟩ := jointRow hn l r
  exact ⟨t,b,h,spec⟩

theorem decideTwo (hn : 4≤n) (l r : Bits) :
    ∃ t b, FirstTwo (row n l r) t b ∧ (b=true ↔ Has n) := by
  obtain ⟨t,b,_,h,spec⟩ := jointRow hn l r
  exact ⟨t+1,b,h,spec⟩

theorem synchronized {s t : ℕ} {a b : Bool} (hn : 4≤n)
    (f : First (row n l r) t a) (g : FirstTwo (row n l r) s b) : s=t+1 ∧ a=b := by
  obtain ⟨u,k,f',g',_⟩ := jointRow hn l r
  obtain ⟨rfl,rfl⟩ := firstUnique f f'
  obtain ⟨h,rfl⟩ := firstTwoUnique g g'
  exact ⟨h,rfl⟩

theorem shiftIff (hn : 4≤n) (l r : Bits) (t : ℕ) (b : Bool) :
    First (row n l r) t b ↔ FirstTwo (row n l r) (t+1) b := by
  obtain ⟨u,k,f,g,_⟩ := jointRow hn l r
  constructor
  · intro h
    obtain ⟨rfl,rfl⟩ := firstUnique h f
    exact g
  · intro h
    obtain ⟨e,rfl⟩ := firstTwoUnique h g
    have eq : t=u := by omega
    rw [eq]
    exact f

theorem yesIff (hn : 4≤n) (l r : Bits) :
    (∃ t, First (row n l r) t true) ↔ Has n := by
  obtain ⟨t,b,f,e⟩ := decideRow hn l r
  constructor
  · rintro ⟨k,g⟩
    exact e.mp (firstUnique f g).2
  · intro good
    exact ⟨t,(e.mpr good) ▸ f⟩

theorem noIff (hn : 4≤n) (l r : Bits) :
    (∃ t, First (row n l r) t false) ↔ ¬Has n := by
  obtain ⟨t,b,f,e⟩ := decideRow hn l r
  constructor
  · rintro ⟨k,g⟩ bad
    have u := (firstUnique f g).2
    rw [e.mpr bad] at u
    contradiction
  · intro bad
    have u : b=false := Bool.eq_false_iff.mpr (fun h => bad (e.mp h))
    exact ⟨t,u ▸ f⟩

theorem twoYesIff (hn : 4≤n) (l r : Bits) :
    (∃ t, FirstTwo (row n l r) t true) ↔ Has n := by
  obtain ⟨t,b,f,e⟩ := decideTwo hn l r
  constructor
  · rintro ⟨k,g⟩
    exact e.mp (firstTwoUnique f g).2
  · intro good
    exact ⟨t,(e.mpr good) ▸ f⟩

theorem twoNoIff (hn : 4≤n) (l r : Bits) :
    (∃ t, FirstTwo (row n l r) t false) ↔ ¬Has n := by
  obtain ⟨t,b,f,e⟩ := decideTwo hn l r
  constructor
  · rintro ⟨k,g⟩ bad
    have u := (firstTwoUnique f g).2
    rw [e.mpr bad] at u
    contradiction
  · intro bad
    have u : b=false := Bool.eq_false_iff.mpr (fun h => bad (e.mp h))
    exact ⟨t,u ▸ f⟩

end TM17.Shuttle
#print axioms TM17.Shuttle.firstTwoUnique
#print axioms TM17.Shuttle.jointRow
#print axioms TM17.Shuttle.decideTwo
#print axioms TM17.Shuttle.synchronized
#print axioms TM17.Shuttle.shiftIff
#print axioms TM17.Shuttle.twoYesIff
#print axioms TM17.Shuttle.twoNoIff
#print axioms TM17.Shuttle.stalled
#print axioms TM17.Shuttle.firstUnique
#print axioms TM17.Shuttle.decideRow
#print axioms TM17.Shuttle.yesIff
#print axioms TM17.Shuttle.noIff
