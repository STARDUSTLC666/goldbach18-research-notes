import BeaconStep
/-! Iteration of the search and four-bit reset. The horizontal
induction adapts PeriodRows to genuine halting at state C reading one. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace TM17.Beacon
variable {p q n i j k : ℕ} {a b : Tape 17}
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


theorem decline (hp : 3≤p) (hq : 2≤q) (bad : ¬(p.Prime ∧ q.Prime)) (l : Bits) :
    ∃ t, 0<t ∧ ∀ r, Go machine t (point p q l r) (point (p-1) (q+1) l r) := by
  by_cases a : p.Prime
  · exact ⟨rightTime p q,by unfold rightTime;omega,
      fun r => rightComposite hp a hq (fun b => bad ⟨a,b⟩) l r⟩
  exact ⟨leftTime p,by unfold leftTime;omega,fun r => leftComposite hp a q l r⟩

theorem complete (hp : 2≤p) (hq : 2≤q) (he : 2 ∣ p+q) (yes : Remaining p q) (l : Bits) :
    ∃ t, 0<t ∧ ∀ r, Go machine t (point p q l (more r)) (point (p+q+1) 3 l r) := by
  induction p using Nat.strong_induction_on generalizing q with
  | ind p ih =>
    by_cases ok : p.Prime ∧ q.Prime
    · exact success ok.1 ok.2 he l
    have large : 3≤p := by
      by_contra! small
      obtain ⟨a,b,ha,hb,e,le⟩ := yes
      have := ha.two_le
      exact ok ⟨(show a=p by omega) ▸ ha,(show b=q by omega) ▸ hb⟩
    obtain ⟨i,hi,first⟩ := decline large hq ok l
    obtain ⟨j,hj,last⟩ := ih (p-1) (by omega) (q:=q+1)
      (by omega) (by omega) (by omega) ((remove hp ok).mp yes)
    rw [show p-1+(q+1)+1=p+q+1 by omega] at last
    exact ⟨i+j,by omega,fun r => (first _).plus (last r)⟩

theorem liftHalt (g : Go machine i a b) (h : HaltAt (view b) j) : HaltAt (view a) (i+j) := by
  unfold HaltAt
  rw [run_add,iterate_sound g]
  exact h

theorem exhausted (hp : 2≤p) (hq : 2≤q) (bad : ¬Remaining p q) (l : Bits) :
    ∃ t, ∀ r, HaltAt (view (point p q l r)) t := by
  induction p using Nat.strong_induction_on generalizing q with
  | ind p ih =>
    have ng : ¬(p.Prime ∧ q.Prime) := fun g => bad ⟨p,q,g.1,g.2,rfl,le_rfl⟩
    by_cases eq : p=2
    · subst p
      exact ⟨_,fun r => failureHalt hq (fun h => ng ⟨by decide,h⟩) l r⟩
    obtain ⟨i,_,first⟩ := decline (by omega : 3≤p) hq ng l
    obtain ⟨j,last⟩ := ih (p-1) (by omega) (q:=q+1)
      (by omega) (by omega) (fun h => bad ((remove hp ng).mpr h))
    exact ⟨i+j,fun r => liftHalt (first r) (last r)⟩

theorem start (hn : 6≤n) : Remaining (n-3) 3 ↔ Has n := by
  constructor
  · rintro ⟨a,b,ha,hb,eq,_⟩
    exact ⟨a,b,ha,hb,by omega⟩
  · rintro ⟨a,b,ha,hb,eq⟩
    by_cases big : 3≤b
    · exact ⟨a,b,ha,hb,by omega,big⟩
    exact ⟨b,a,hb,ha,by omega,by omega⟩

theorem row (hn : 6≤n) (he : 2∣n) (yes : Has n) :
    ∃ t, 0<t ∧ ∀ r, Go machine t (entry n (more r)) (entry (n+4) r) := by
  have g := complete (p:=n-3) (q:=3) (by omega) (by decide)
    (by omega) ((start hn).mpr yes) []
  rw [show n-3+3+1=n+4-3 by omega] at g
  exact g

theorem failure (hn : 6≤n) (_he : 2∣n) (no : ¬Has n) :
    ∃ t, ∀ r, HaltAt (view (entry n r)) t :=
  exhausted (by omega : 2≤n-3) (by decide : 2≤3) (fun h => no ((start hn).mp h)) []

def fuel : ℕ → Bits → Bits
  | 0,r => r
  | k+1,r => more (fuel k r)

/-- Arbitrary outer bits can follow the k fixed-length blocks. -/
theorem rows (hn : 6≤n) (he : 2∣n) (yes : ∀ j<k, Has (n+4*j)) :
    ∃ t, k≤t ∧ ∀ r, Go machine t (entry n (fuel k r)) (entry (n+4*k) r) := by
  induction k generalizing n with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero]
    exact ⟨0,le_rfl,fun r => Go.refl _ _⟩
  | succ k ih =>
    obtain ⟨i,hi,first⟩ := row hn he (yes 0 (by omega))
    have rest (j : ℕ) (hj : j<k) : Has (n+4+4*j) := by
      rw [show n+4+4*j=n+4*(j+1) by omega]
      exact yes (j+1) (by omega)
    obtain ⟨j,hj,last⟩ := ih (n:=n+4) (by omega) (by omega) rest
    rw [show n+4*(k+1)=n+4+4*k by omega]
    exact ⟨i+j,by omega,fun r => (first _).plus (last r)⟩

theorem unsafeRows (hn : 6≤n) (he : 2∣n) (bad : ¬Has (n+4*k)) :
    ∃ t, ∀ r, HaltAt (view (entry n (fuel k r))) t := by
  induction k generalizing n with
  | zero =>
    have no : ¬Remaining (n-3) 3 := fun h => bad ((start hn).mp h)
    exact exhausted (by omega : 2≤n-3) (by decide : 2≤3) no []
  | succ k ih =>
    by_cases ok : Has n
    · obtain ⟨i,_,first⟩ := row hn he ok
      rw [show n+4*(k+1)=n+4+4*k by omega] at bad
      obtain ⟨j,last⟩ := ih (n:=n+4) (by omega) (by omega) bad
      exact ⟨i+j,fun r => liftHalt (first _) (last r)⟩
    have no : ¬Remaining (n-3) 3 := fun h => ok ((start hn).mp h)
    obtain ⟨t,g⟩ := exhausted (by omega : 2≤n-3) (by decide : 2≤3) no []
    exact ⟨t,fun r => g (fuel (k+1) r)⟩

end TM17.Beacon
#print axioms TM17.Beacon.failure
#print axioms TM17.Beacon.row
#print axioms TM17.Beacon.rows
#print axioms TM17.Beacon.unsafeRows
