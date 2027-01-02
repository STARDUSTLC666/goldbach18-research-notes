import Witness
import Actions
/-! Sharp hardware cost follows from the two reference traces
and a simultaneous obstruction for both first-read assignments. -/
set_option autoImplicit false
namespace Cut104
open ZeroStart
variable {n : ℕ} {z : Sample} {t : ℕ}

def liftRule (h : n ≤ 16) (m : Machine n) : Machine 16 := fun s b =>
  if l : s.val < n then
    (m ⟨s.val,l⟩ b).map fun (w,d,u) => (w,d,u.castLE h)
  else none

theorem liftPlays (h : n ≤ 16) (m : Machine n) (s : Fin n) (x : ℤ → Bool)
    (w : Word) (a : plays m s x w) : plays (liftRule h m) (s.castLE h) x w := by
  induction w generalizing s x with
  | nil => exact True.intro
  | cons b w ih =>
    rw [plays] at a ⊢
    obtain ⟨u,e,g⟩ := a
    exact ⟨_,by simp [liftRule,s.isLt,e],ih _ _ g⟩

def hole {n : ℕ} (m : Machine n) := ∃ q b, m q b=none

theorem liftHole (h : n ≤ 16) (m : Machine n) (a : hole m) : hole (liftRule h m) := by
  obtain ⟨q,b,g⟩ := a
  exact ⟨q.castLE h,b,by simp [liftRule,q.isLt,g]⟩

def exactSize (z : Sample) :=
  IsLeast {k | ∃ m : Machine k, occurs m (moves z)} 16 ∧
  IsLeast {k | ∃ m : Machine k, hole m ∧ occurs m (moves z)} 17

theorem total (force : TotalForces z) (m : Machine 16) (o : occurs m (moves z)) :
    ¬hole m := by
  obtain ⟨s,x,a⟩ := o
  rintro ⟨q,b,h⟩
  exact force m s x ((corresponds z m s x _ _).mp a) q b h

theorem sharp (u : Both z t) (force : TotalForces z) : exactSize z := by
  obtain ⟨⟨a,_,f⟩,⟨b,_,g⟩⟩ := u
  constructor
  · refine ⟨⟨quick,a.state,cells a.back a.fore,(corresponds z quick _ _ _ _).mpr f⟩,?_⟩
    rintro k ⟨m,s,x,y⟩
    by_contra! lt
    have h : k ≤ 16 := by omega
    have ok : occurs (liftRule h m) (moves z) := ⟨_,_,liftPlays h m s x _ y⟩
    exact total force _ ok ⟨15,false,by simp [liftRule,show ¬ (15:ℕ)<k by omega]⟩
  · refine ⟨⟨gate,⟨16,false,rfl⟩,b.state,cells b.back b.fore,(corresponds z gate _ _ _ _).mpr g⟩,?_⟩
    rintro k ⟨m,hole',s,x,y⟩
    by_contra! lt
    have h : k ≤ 16 := by omega
    exact total force (liftRule h m) ⟨_,_,liftPlays h m s x _ y⟩ (liftHole h m hole')

theorem priceLift (h : n ≤ 16) (m : Machine n) {k : ℕ} {w : Word}
    (b : Cost (liftRule h m) w k) : Cost m w k := by
  rintro _ v e ⟨s,x,o⟩
  exact b e ⟨_,_,liftPlays h m s x v o⟩

end Cut104
#print axioms Cut104.sharp
