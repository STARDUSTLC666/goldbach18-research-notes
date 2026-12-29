import LatchSlot
/-! Both repairs support arbitrarily many complete rows.
The line induction follows R91 PivotLine. -/
set_option autoImplicit false
set_option maxHeartbeats 3300000
namespace TM17.Latch.Fixed
variable {p q n i j k : ℕ}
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


variable {f : Free} (fix : Repair f)
include fix

theorem decline (hp : 2≤p) (hq : 3≤q) (bad : ¬(p.Prime ∧ q.Prime)) (l : Bits) :
    ∃ t, 0<t ∧ ∀ r, Go (fill f) t (point p q l r) (point (p-1) (q+1) l r) := by
  by_cases a : p.Prime
  · exact ⟨stopTime p q+(2*p+8+extra f),by omega,
      fun r => rightRepair fix a (by omega) (fun b => bad ⟨a,b⟩) l r⟩
  exact ⟨leftTime p,by unfold leftTime;omega,fun r => inheritGo f (leftComposite hp a q l r)⟩

theorem complete (hp : 2≤p) (hq : 3≤q) (he : 2 ∣ p+q) (yes : Remaining p q) (l : Bits) :
    ∃ t, 0<t ∧ ∀ r, Go (fill f) t (point p q l (more r)) (point (p+q-1) 3 l r) := by
  induction p using Nat.strong_induction_on generalizing q with
  | ind p ih =>
    by_cases ok : p.Prime ∧ q.Prime
    · obtain ⟨t,lo,path⟩ := success ok.1 ok.2 hq he l
      exact ⟨t,lo,fun r => inheritGo f (path r)⟩
    have large : 3≤p := by
      by_contra! small
      obtain ⟨a,b,ha,hb,e,le⟩ := yes
      have := ha.two_le
      exact ok ⟨(show a=p by omega) ▸ ha,(show b=q by omega) ▸ hb⟩
    obtain ⟨i,hi,first⟩ := decline fix (by omega) hq ok l
    obtain ⟨j,hj,last⟩ := ih (p-1) (by omega) (q:=q+1)
      (by omega) (by omega) (by omega) ((remove hp ok).mp yes)
    rw [show p-1+(q+1)-1=p+q-1 by omega] at last
    exact ⟨i+j,by omega,fun r => (first _).plus (last r)⟩

def endFrame (n : ℕ) (r : Bits) : Tape 17 :=
  R 1 [true,false,true,true] (false::one n (false::false::r))
theorem tailLoop (n : ℕ) (r : Bits) :
    Go (fill f) 2 (endFrame n r) (endFrame n r) := by rcases fix with rfl|rfl <;> rfl

theorem exhausted (hp : 2≤p) (hq : 3≤q) (bad : ¬Remaining p q) :
    ∃ t, ∀ r, Go (fill f) t (point p q [] r) (endFrame (p+q) r) := by
  induction p using Nat.strong_induction_on generalizing q with
  | ind p ih =>
    have ng : ¬(p.Prime ∧ q.Prime) := fun g => bad ⟨p,q,g.1,g.2,rfl,le_rfl⟩
    by_cases eq : p=2
    · subst p
      obtain ⟨i,_,g⟩ := decline fix (by decide : 2≤2) hq ng []
      refine ⟨i,fun r => ?_⟩
      unfold endFrame
      rw [show 2+q=q+1+1 by omega]
      exact g r
    obtain ⟨i,_,first⟩ := decline fix hp hq ng []
    obtain ⟨j,last⟩ := ih (p-1) (by omega) (q:=q+1)
      (by omega) (by omega) (fun h => bad ((remove hp ng).mpr h))
    rw [show p-1+(q+1)=p+q by omega] at last
    exact ⟨i+j,fun r => (first r).plus (last r)⟩

omit fix in
theorem start (hn : 6≤n) : Remaining (n-3) 3 ↔ Has n := by
  constructor
  · rintro ⟨a,b,ha,hb,eq,_⟩
    exact ⟨a,b,ha,hb,by omega⟩
  · rintro ⟨a,b,ha,hb,eq⟩
    by_cases big : 3≤b
    · exact ⟨a,b,ha,hb,by omega,big⟩
    exact ⟨b,a,hb,ha,by omega,by omega⟩

theorem failure (hn : 6≤n) (no : ¬Has n) :
    ∃ t, ∀ r, Go (fill f) t (lane n r) (endFrame n r) := by
  have g := exhausted fix (by omega : 2≤n-3) (by decide : 3≤3)
    (fun h => no ((start hn).mp h))
  rw [show n-3+3=n by omega] at g
  exact g

theorem row (hn : 6≤n) (he : 2∣n) (yes : Has n) :
    ∃ t, 0<t ∧ ∀ r, Go (fill f) t (lane n (more r)) (lane (n+2) r) := by
  have g := complete fix (p:=n-3) (q:=3) (by omega) (by decide)
    (by omega) ((start hn).mpr yes) []
  rw [show n-3+3-1=n+2-3 by omega] at g
  exact g

theorem rows (hn : 6≤n) (he : 2∣n) (yes : ∀ j<k, Has (n+2*j)) :
    ∃ t, k≤t ∧ ∀ r, Go (fill f) t (lane n (fuel k r)) (lane (n+2*k) r) := by
  induction k generalizing n with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero]
    exact ⟨0,le_rfl,fun r => Go.refl _ _⟩
  | succ k ih =>
    obtain ⟨i,hi,first⟩ := row fix hn he (yes 0 (by omega))
    have rest (j : ℕ) (hj : j<k) : Has (n+2+2*j) := by
      rw [show n+2+2*j=n+2*(j+1) by omega]
      exact yes (j+1) (by omega)
    obtain ⟨j,hj,last⟩ := ih (n:=n+2) (by omega) (by omega) rest
    rw [show n+2*(k+1)=n+2+2*k by omega]
    exact ⟨i+j,by omega,fun r => (first _).plus (last r)⟩

theorem reachLane (hn : 6≤n) (he : 2∣n) (yes : ∀ j<k, Has (n+2*j)) :
    ∃ t, k≤t ∧ run (fill f) (view (lane n [])) t=some (view (lane (n+2*k) [])) := by
  obtain ⟨t,le,path⟩ := rows fix hn he yes
  have a := iterate_sound (path [])
  rw [padded _ (blanks k)] at a
  exact ⟨t,le,a⟩

theorem sequence (hn : 6≤n) (he : 2∣n) (yes : ∀ j<k, Has (n+2*j)) :
    ∃ t, seedTime n+k≤t ∧ run (fill f) (seed n) t=some (view (lane (n+2*k) [])) := by
  have first := (common f (launch n hn he)).1
  obtain ⟨t,lo,g⟩ := reachLane fix hn he yes
  refine ⟨seedTime n+t,by omega,?_⟩
  rw [run_add,first]
  exact g
end TM17.Latch.Fixed
#print axioms TM17.Latch.Fixed.failure
#print axioms TM17.Latch.Fixed.sequence
#print axioms TM17.Latch.Fixed.tailLoop
