import OrbitStep
/-! The two tracks advance independently by 4. The right suffix
for every finite number of successes consists entirely of zeros.
Adapted from BeaconLine, with a two-step cycle on exhaustion. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace TM17.Orbit17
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

def endFrame (n : ℕ) (r : Bits) : Tape 17 :=
  R 1 [false] (false::false::one (n+4) (false::false::r))

theorem tailLoop (n : ℕ) (r : Bits) :
    Go machine 2 (endFrame n r) (endFrame n r) := rfl

theorem exhausted (hp : 2≤p) (hq : 2≤q) (bad : ¬Remaining p q) :
    ∃ t, ∀ r, Go machine t (point p q [false,false] r) (endFrame (p+q) r) := by
  induction p using Nat.strong_induction_on generalizing q with
  | ind p ih =>
    have ng : ¬(p.Prime ∧ q.Prime) := fun g => bad ⟨p,q,g.1,g.2,rfl,le_rfl⟩
    by_cases eq : p=2
    · subst p
      have next (r : Bits) : Go machine 1 (stopWord q [false,false] r) (endFrame (2+q) r) := by
        unfold endFrame
        rw [show 2+q+4=q+6 by omega]
        rfl
      exact ⟨_,fun r => (edge hq (fun h => ng ⟨by decide,h⟩) _ _).plus (next r)⟩
    obtain ⟨i,_,first⟩ := decline (by omega : 3≤p) hq ng [false,false]
    obtain ⟨j,last⟩ := ih (p-1) (by omega) (q:=q+1)
      (by omega) (by omega) (fun h => bad ((remove hp ng).mpr h))
    rw [show p-1+(q+1)=p+q by omega] at last
    exact ⟨i+j,fun r => (first r).plus (last r)⟩

theorem start (hn : 6≤n) : Remaining (n-3) 3 ↔ Has n := by
  constructor
  · rintro ⟨a,b,ha,hb,eq,_⟩
    exact ⟨a,b,ha,hb,by omega⟩
  · rintro ⟨a,b,ha,hb,eq⟩
    by_cases big : 3≤b
    · exact ⟨a,b,ha,hb,by omega,big⟩
    exact ⟨b,a,hb,ha,by omega,by omega⟩

def lane (n : ℕ) (r : Bits) := point (n-3) 3 [false,false] r

theorem failure (hn : 6≤n) (no : ¬Has n) :
    ∃ t, ∀ r, Go machine t (lane n r) (endFrame n r) := by
  have g := exhausted (by omega : 2≤n-3) (by decide : 2≤3)
    (fun h => no ((start hn).mp h))
  rw [show n-3+3=n by omega] at g
  exact g

theorem row (hn : 6≤n) (he : 2∣n) (yes : Has n) :
    ∃ t, 0<t ∧ ∀ r, Go machine t (lane n (more r)) (lane (n+4) r) := by
  have g := complete (p:=n-3) (q:=3) (by omega) (by decide)
    (by omega) ((start hn).mpr yes) [false,false]
  rw [show n-3+3+1=n+4-3 by omega] at g
  exact g

def fuel : ℕ → Bits → Bits
  | 0,r => r
  | k+1,r => more (fuel k r)

/-- Arbitrary outer bits can follow the k fixed-length blocks. -/
theorem rows (hn : 6≤n) (he : 2∣n) (yes : ∀ j<k, Has (n+4*j)) :
    ∃ t, k≤t ∧ ∀ r, Go machine t (lane n (fuel k r)) (lane (n+4*k) r) := by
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

theorem blanks (k : ℕ) : AllZero (fuel k []) := by
  induction k with
  | zero => exact allZero_nil
  | succ k ih => exact allZero_zero 4 ih

theorem padded (n : ℕ) {r : Bits} (h : AllZero r) :
    view (lane n r) = view (lane n []) := by
  refine Prod.ext rfl ?_
  funext i
  cases i with
  | negSucc j => rfl
  | ofNat j =>
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
    | j+7 => exact (h j).trans (allZero_nil j).symm

theorem reachLane (hn : 6≤n) (he : 2∣n) (yes : ∀ j<k, Has (n+4*j)) :
    ∃ t, k≤t ∧ run machine (view (lane n [])) t=some (view (lane (n+4*k) [])) := by
  obtain ⟨t,le,path⟩ := rows hn he yes
  have a := iterate_sound (path [])
  rw [padded _ (blanks k)] at a
  exact ⟨t,le,a⟩

end TM17.Orbit17
#print axioms TM17.Orbit17.exhausted
#print axioms TM17.Orbit17.failure
#print axioms TM17.Orbit17.tailLoop
#print axioms TM17.Orbit17.reachLane
