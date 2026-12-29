import GateFinite
/-! Instantiation for the 17-state Fold table.  The declaration of fold
is a copy of TM17.Fold.program, from R75.  See NOTICE. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace TM17.Gate

def fold : Machine 17
  | 0 => (some (true,true,10),some (true,true,0))
  | 1 => (some (false,false,12),some (false,true,1))
  | 2 => (some (true,false,1),some (false,true,2))
  | 3 => (some (true,true,14),some (true,false,14))
  | 4 => (some (true,false,15),some (true,true,2))
  | 5 => (some (true,false,12),some (false,true,5))
  | 6 => (some (true,false,6),some (false,false,7))
  | 7 => (some (true,false,7),some (true,false,8))
  | 8 => (some (false,true,0),some (true,true,11))
  | 9 => (some (false,true,9),some (true,true,4))
  | 10 => (some (false,true,3),some (true,true,13))
  | 11 => (some (true,true,5),some (false,true,11))
  | 12 => (some (false,false,6),some (true,true,1))
  | 13 => (some (false,true,1),some (false,true,13))
  | 14 => (some (true,false,16),some (true,true,12))
  | 15 => (some (false,false,9),some (true,false,15))
  | _ => (some (false,false,15),some (true,false,16))

def changesSix (m : M) : Prop :=
  ∀ s b, ¬six s b → act m s b = act fold s b

def total (m : M) : Prop := ∀ s b, act m s b ≠ none

private theorem fixedFacts : ∀ s b, ¬six s b →
    act fold s b ≠ none ∧
    act fold s b ≠ some (true,true,2) ∧
    ∀ w d, act fold s b ≠ some (w,d,4) ∧ act fold s b ≠ some (w,d,9) := by
  unfold six hub port
  decide +kernel

theorem core {m : M} (h : changesSix m) : Skeleton m := by
  constructor
  · intro s b w d t eq inside
    by_contra out
    rw [h s b out] at eq
    have facts := (fixedFacts s b out).2.2 w d
    rcases inside with rfl|rfl
    · exact facts.1 eq
    · exact facts.2 eq
  · intro s eq
    by_contra out
    have f : ¬six s true := by simp [six,out]
    rw [h s true f] at eq
    exact (fixedFacts s true f).2.1 eq
  · rw [h 1 true (by unfold six port hub; decide)]; rfl
  · rw [h 2 false (by unfold six port hub; decide)]; rfl
  · rw [h 2 true (by unfold six port hub; decide)]; rfl

theorem locked {m : M} (h : changesSix m) (r : ready m) (g : sweep m) :
    shape m ∧ total m := by
  refine ⟨forced (core h) r g, ?_⟩
  intro s b
  by_cases e : six s b
  · exact required (core h) r g s b e
  · rw [h s b e];exact (fixedFacts s b e).1

theorem lockedFinite {m : M} (h : changesSix m) (r : finiteTest m) (g : sweep m) :
    shape m ∧ total m :=
  locked h (fromFinite r) g

theorem original : changesSix fold ∧ finiteTest fold ∧ sweep fold := by
  refine ⟨fun _ _ _ => rfl, ?_, ?_⟩
  · intro s a
    rcases a with rfl|rfl
    · exact ⟨3,3,2,(15,move (move (move (blocks 3 3) false false) true true) true false),
        by decide,by decide,rfl,rfl⟩
    · exact ⟨3,3,0,(15,move (blocks 3 3) false false),by decide,by decide,rfl,rfl⟩
  · let u := blocks 0 5
    exact ⟨u,2,(9,move (move u false false) false true),9,4,rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms locked
#print axioms lockedFinite
#print axioms original
end TM17.Gate
