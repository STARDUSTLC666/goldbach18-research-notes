import Lower107
import Result107
/-! Optimal experiments on the actual two-way tape, restarting
at the original state for each test. -/
set_option autoImplicit false
set_option maxHeartbeats 350000000
set_option maxRecDepth 46000
namespace Shape107
def kind (v : V) : V := if v=3 then 2 else if v=7 then 6 else v
def alpha : Tape := fun i => decide (i= -7 ∨ i= -6 ∨ i= -2 ∨ i= -1)
def beta : Tape := fun i => decide (i= -1)
def gamma : Tape := fun i => decide (i= -5 ∨ i= -4 ∨ i=0 ∨ i=1)
def delta : Tape := fun i => decide (i= -2 ∨ i= -1)

def readout (v : V) (x : Tape) (i : ℕ) := (out v x i).1
def digits (v : V) :=
  (readout v alpha 2,readout v alpha 3,readout v alpha 30,readout v alpha 31,readout v beta 2)
def extra (v : V) :=
  (readout v delta 2,readout v delta 3,readout v gamma 28,readout v gamma 29,readout v beta 2)
theorem checkTwo : ∀ v w : V, digits v=digits w → kind v=kind w := by decide +kernel
theorem checkThree : ∀ v w : V, extra v=extra w → kind v=kind w := by decide +kernel

theorem sameKind (v : V) (f : Tape) (i : ℕ) : out (kind v) f i=out v f i := by
  unfold kind
  split
  next h => subst v;exact eq23 _ _
  split
  next h => subst v;exact eq67 _ _
  rfl

theorem six (v w : V) : equivalent v w ↔ kind v=kind w := by
  constructor
  · intro h
    apply checkTwo
    unfold digits readout
    simp only [h alpha 2,h alpha 3,h alpha 30,h alpha 31,h beta 2]
  · intro h f i
    rw [←sameKind v f i,←sameKind w f i,h]

def twoProbes (x y : Tape) (m n : ℕ) := ∀ v w : V,
  prefixEq v w x m → prefixEq v w y n → equivalent v w

theorem sufficient : twoProbes alpha beta 32 3 := by
  intro v w x y
  apply (six _ _).mpr
  apply checkTwo
  simp only [digits,readout,x 2 (by decide),x 3 (by decide),x 30 (by decide),
    x 31 (by decide),y 2 (by decide)]

def mark (b : Bool) (f : Tape) := f 0=false ∧ f (-1)=true ∧ f (-2)=b
theorem pairNeeds {x y : Tape} {m n : ℕ} (h : twoProbes x y m n) :
    (mark true x ∧ mark false y) ∨ (mark true y ∧ mark false x) := by
  have left : mark true x ∨ mark true y := by
    by_contra! no
    have g := h 2 4 (fun i _ => needA x no.1 i) (fun i _ => needA y no.2 i)
    exact absurd ((six 2 4).mp g) (by decide)
  have right : mark false x ∨ mark false y := by
    by_contra! no
    have g := h 2 6 (fun i _ => needB x no.1 i) (fun i _ => needB y no.2 i)
    exact absurd ((six 2 6).mp g) (by decide)
  have clash (f : Tape) (a : mark true f) (b : mark false f) : False :=
    absurd (a.2.2.symm.trans b.2.2) (by decide)
  rcases left with l|l <;> rcases right with r|r
  · exact (clash x l r).elim
  · exact .inl ⟨l,r⟩
  · exact .inr ⟨l,r⟩
  · exact (clash y l r).elim

theorem oneNever (f : Tape) : ∃ v w, equalOn v w f ∧ ¬equivalent v w := by
  by_cases a : mark true f
  · have n : ¬mark false f := fun b => absurd (a.2.2.symm.trans b.2.2) (by decide)
    exact ⟨2,6,needB f n,fun g => absurd ((six 2 6).mp g) (by decide)⟩
  exact ⟨2,4,needA f a,fun g => absurd ((six 2 4).mp g) (by decide)⟩

theorem optimal {x y : Tape} {m n : ℕ} (h : twoProbes x y m n) :
    32 ≤ max m n ∧ 3 ≤ min m n ∧ 35 ≤ m+n := by
  have z : 32 ≤ max m n := by
    by_contra! b
    obtain ⟨r,s⟩ : (x 0=false ∧ x (-1)=true) ∧ (y 0=false ∧ y (-1)=true) := by
      rcases pairNeeds h with ⟨a,c⟩|⟨c,a⟩ <;>
        exact ⟨⟨a.1,a.2.1⟩,c.1,c.2.1⟩
    have g := h 0 1 (fun i l => onBoth x r.1 r.2 i (by omega))
      (fun i l => onBoth y s.1 s.2 i (by omega))
    exact absurd ((six 0 1).mp g) (by decide)
  have a : 3 ≤ m := by
    by_contra! b
    obtain ⟨v,w,p,q⟩ := oneNever y
    exact q (h v w (fun i l => firstTwo _ _ _ i (by omega)) (fun i _ => p i))
  have d : 3≤n := by
    by_contra! b
    obtain ⟨v,w,p,q⟩ := oneNever x
    exact q (h v w (fun i _ => p i) (fun i l => firstTwo _ _ _ i (by omega)))
  exact ⟨z,by omega,by omega⟩

theorem three : ∀ v w : V, prefixEq v w gamma 30 → prefixEq v w delta 4 →
    prefixEq v w beta 3 → equivalent v w := by
  intro v w g d b
  apply (six _ _).mpr
  apply checkThree
  simp only [extra,readout,g 28 (by decide),g 29 (by decide),
    d 2 (by decide),d 3 (by decide),b 2 (by decide)]

theorem anyNumber : (∀ f, prefixEq 0 1 f 29) ∧ ¬equivalent 0 1 :=
  ⟨onAny,fun g => absurd ((six 0 1).mp g) (by decide)⟩
end Shape107
#print axioms Shape107.six
#print axioms Shape107.oneNever
#print axioms Shape107.sufficient
#print axioms Shape107.optimal
#print axioms Shape107.three
#print axioms Shape107.anyNumber
