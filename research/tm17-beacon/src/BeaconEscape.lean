import BeaconLeft
/-! After crossing an edge, a live path is forced unless the right
edge is crossed in F or O. In that case the blank step returns to the edge. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace TM17.Beacon.Boundary

variable {s q : State} {x : Belt} {b w : Bool} {c : Config 17}

def leftTargets (s : State) : Prop :=
  s=1 ∨ s=2 ∨ s=6 ∨ s=7 ∨ s=8 ∨ s=9 ∨ s=12 ∨ s=14 ∨ s=15

def rightTargets (s : State) : Prop :=
  s=0 ∨ s=1 ∨ s=3 ∨ s=4 ∨ s=8 ∨ s=10 ∨ s=11 ∨ s=13 ∨ s=16

instance leftTargetTest (s : State) : Decidable (leftTargets s) := by unfold leftTargets;infer_instance
instance rightTargetTest (s : State) : Decidable (rightTargets s) := by unfold rightTargets;infer_instance

private def classified (s : State) (b : Bool) : Bool :=
  match act machine s b with
  | none => true
  | some (_,false,q) => decide (leftTargets q)
  | some (_,true,q) => decide (rightTargets q ∨ q=5 ∨ q=14)

private theorem allCases : ∀ s b, classified s b=true := by decide +kernel

theorem leftClass (a : act machine s b=some (w,false,q)) : leftTargets q := by
  have g := allCases s b
  unfold classified at g
  rw [a] at g
  exact of_decide_eq_true g

theorem rightClass (a : act machine s b=some (w,true,q)) : rightTargets q ∨ q=5 ∨ q=14 := by
  have g := allCases s b
  unfold classified at g
  rw [a] at g
  exact of_decide_eq_true g

def leftDrifts (s : State) := s=2 ∨ s=6 ∨ s=9 ∨ s=12 ∨ s=14 ∨ s=15

def west (z : Config 17) := leftDrifts z.1 ∧ Z z.2 0

theorem blankLeft (h : Z x 0) (b : Bool) : Z (left x b) 0 := by
  intro i hi
  rw [leftBit _ _ hi]
  exact h _ (by omega)

theorem westStep (h : west c) : ∃ y, step machine c=some y ∧ west y := by
  obtain ⟨s,x⟩ := c
  change leftDrifts s ∧ Z x 0 at h
  obtain ⟨choices,z⟩ := h
  have e := z 0 (by decide)
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals exact ⟨_,toLeft e rfl,by unfold west leftDrifts;exact ⟨by dsimp only;decide,blankLeft z _⟩⟩

theorem westLive (choices : leftTargets s) (z : Z x 0) : Live (s,x) := by
  have drift (h : leftDrifts s) : Live (s,x) := closedLive westStep (show west (s,x) from ⟨h,z⟩)
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact safeLive (Safe.b _ (fun i _ _ _ _ h f _ => by rw [z i (by omega)] at f;contradiction)
      (Or.inl (z 0 (by decide))))
  · exact drift (by unfold leftDrifts;decide)
  · exact drift (by unfold leftDrifts;decide)
  · exact safeLive (Safe.h _ (fun i _ le b f => by rw [z i (by omega)] at f;contradiction))
  · exact safeLive (Safe.i _ z)
  · exact drift (by unfold leftDrifts;decide)
  · exact drift (by unfold leftDrifts;decide)
  · exact drift (by unfold leftDrifts;decide)
  · exact drift (by unfold leftDrifts;decide)

def clear (x : Belt) := ∀ i : ℤ, 0≤i → x i=false

theorem blankRight (h : clear x) (b : Bool) : clear (right x b) := by
  intro i hi
  rw [right,ite_eq_right (show i+1≠0 by omega)]
  exact h _ (by omega)

inductive East : Config 17 → Prop
  | ray (s : State) (x : Belt) (ok : rightTargets s) (z : clear x) : East (s,x)
  | turn (x : Belt) (z : clear x) (prior : x (-1)=true) : East (5,x)
  | home (x : Belt) (head : x 0=true) (z : ∀ i : ℤ, 1≤i → x i=false) : East (12,x)

theorem eastStep (h : East c) : ∃ y, step machine c=some y ∧ East y := by
  cases h with
  | ray s x ok z =>
    have e := z 0 (by decide)
    rcases ok with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,toRight e rfl,East.ray _ _ (by decide) (blankRight z _)⟩
    · exact ⟨_,toRight e rfl,East.ray _ _ (by decide) (blankRight z _)⟩
    · exact ⟨_,toRight e rfl,East.ray _ _ (by decide) (blankRight z _)⟩
    · exact ⟨_,toRight e rfl,East.ray _ _ (by decide) (blankRight z _)⟩
    · exact ⟨_,toRight e rfl,East.ray _ _ (by decide) (blankRight z _)⟩
    · exact ⟨_,toRight e rfl,East.ray _ _ (by decide) (blankRight z _)⟩
    · exact ⟨_,toRight e rfl,East.turn _ (blankRight z _) rfl⟩
    · exact ⟨_,toRight e rfl,East.ray _ _ (by decide) (blankRight z _)⟩
    · exact ⟨_,toRight e rfl,East.ray _ _ (by decide) (blankRight z _)⟩
  | turn x z prior =>
    refine ⟨_,toLeft (z 0 (by decide)) rfl,East.home _ prior ?_⟩
    intro i hi
    unfold left
    split
    · rfl
    · exact z _ (by omega)
  | home x head z =>
    refine ⟨_,toRight head rfl,East.ray _ _ (by decide) ?_⟩
    intro i hi
    rw [right,ite_eq_right (show i+1≠0 by omega)]
    exact z _ (by omega)

theorem eastLive (choices : rightTargets s) (z : clear x) : Live (s,x) :=
  closedLive eastStep (East.ray s x choices z)

end TM17.Beacon.Boundary
#print axioms TM17.Beacon.Boundary.westLive
#print axioms TM17.Beacon.Boundary.eastLive
