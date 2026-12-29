import HatchReturn
/-! Whole rows from (n−2,2), or any suffix. Both exterior tapes are arbitrary.
The least right-hand summand is retained with its complementary prime.
Adapted in part from R85 NextLine. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace TM17.Hatch
variable {p q n : ℕ}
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

theorem decline (hp : 2≤p) (hq : 2≤q) (bad : ¬(p.Prime ∧ q.Prime)) :
    ∃ t, 0<t ∧ ∀ k l r, Go machine (t+delay k) (point p q (pad k l) r)
      (point (p-1) (q+1) (pad k l) r) := by
  by_cases a : p.Prime
  · exact ⟨rightTime p q,by unfold rightTime;omega,
      fun k l r => rightComposite a hq (fun b => bad ⟨a,b⟩) k l r⟩
  exact ⟨leftTime p,by unfold leftTime;omega,leftComposite hp a q⟩

def First (n q a b : ℕ) : Prop :=
  a.Prime ∧ b.Prime ∧ a+b=n ∧ q≤b ∧
    ∀ x y : ℕ, x.Prime → y.Prime → x+y=n → q≤y → b≤y

theorem complete (hp : 2≤p) (hq : 2≤q) (yes : Remaining p q) :
    ∃ a b t, First (p+q) q a b ∧ 0<t ∧
      ∀ k l r, Go machine (t+(b-q)*delay k) (point p q (pad k l) r)
        (dock (record a b (pad k l)) r) := by
  induction p using Nat.strong_induction_on generalizing q with
  | ind p ih =>
    by_cases ok : p.Prime ∧ q.Prime
    · refine ⟨p,q,bothTime p q,⟨ok.1,ok.2,rfl,le_rfl,fun _ _ _ _ _ h => h⟩,
        by unfold bothTime;omega,?_⟩
      intro k l r
      rw [Nat.sub_self,Nat.zero_mul,Nat.add_zero]
      exact success ok.1 ok.2 _ _
    have large : 3≤p := by
      by_contra! small
      obtain ⟨a,b,ha,hb,e,le⟩ := yes
      have := ha.two_le
      exact ok ⟨(show a=p by omega) ▸ ha,(show b=q by omega) ▸ hb⟩
    obtain ⟨i,hi,first⟩ := decline hp hq ok
    obtain ⟨a,b,j,⟨ha,hb,e,le,least⟩,hj,last⟩ := ih (p-1) (by omega) (q:=q+1)
      (by omega) (by omega) ((remove hp ok).mp yes)
    refine ⟨a,b,i+j,⟨ha,hb,by omega,by omega,?_⟩,by omega,?_⟩
    · intro x y hx hy eq ge
      apply least x y hx hy (by omega)
      by_contra! low
      exact ok ⟨(show x=p by omega) ▸ hx,(show y=q by omega) ▸ hy⟩
    intro k l r
    exact ((first k l r).plus (last k l r)).time
      (by rw [show b-q=b-(q+1)+1 by omega,Nat.succ_mul];omega)

theorem exhausted (hp : 2≤p) (hq : 2≤q) (bad : ¬Remaining p q) :
    ∃ t, 0<t ∧ ∀ k l r, Go machine (t+(p-1)*delay k) (point p q (pad k l) r)
      (point 1 (p+q-1) (pad k l) r) := by
  induction p using Nat.strong_induction_on generalizing q with
  | ind p ih =>
    have ng : ¬(p.Prime ∧ q.Prime) := fun g => bad ⟨p,q,g.1,g.2,rfl,le_rfl⟩
    obtain ⟨i,hi,first⟩ := decline hp hq ng
    by_cases eq : p=2
    · subst p
      rw [show 2+q-1=q+1 by omega]
      refine ⟨i,hi,?_⟩
      intro k l r
      rw [show 2-1=1 by decide,Nat.one_mul]
      exact first k l r
    obtain ⟨j,hj,last⟩ := ih (p-1) (by omega) (q:=q+1)
      (by omega) (by omega) (fun h => bad ((remove hp ng).mpr h))
    rw [show p-1+(q+1)=p+q by omega] at last
    refine ⟨i+j,by omega,?_⟩
    intro k l r
    apply ((first k l r).plus (last k l r)).time
    have e : (p-1)*delay k=(p-1-1)*delay k + delay k := by
      rw [←Nat.succ_mul,show (p-1-1).succ=p-1 by omega]
    omega

theorem start (hn : 4≤n) : Remaining (n-2) 2 ↔ Has n := by
  constructor
  · rintro ⟨a,b,ha,hb,eq,_⟩
    exact ⟨a,b,ha,hb,by omega⟩
  · rintro ⟨a,b,ha,hb,eq⟩
    exact ⟨a,b,ha,hb,by omega,hb.two_le⟩

def lane (n : ℕ) (l r : Bits) := point (n-2) 2 l r

theorem failure (hn : 4≤n) (no : ¬Has n) :
    ∃ t, 0<t ∧ ∀ k l r, Go machine (t+(n-3)*delay k) (lane n (pad k l) r)
      (point 1 (n-1) (pad k l) r) := by
  have g := exhausted (by omega : 2≤n-2) (by decide : 2≤2)
    (fun h => no ((start hn).mp h))
  rw [show n-2+2=n by omega,show n-2-1=n-3 by omega] at g
  exact g

theorem row (hn : 4≤n) (yes : Has n) :
    ∃ a b t, First n 2 a b ∧ 0<t ∧
      ∀ k l r, Go machine (t+(b-2)*delay k) (lane n (pad k l) r)
        (dock (record a b (pad k l)) r) := by
  have g := complete (p:=n-2) (q:=2) (by omega) (by decide) ((start hn).mpr yes)
  rw [show n-2+2=n by omega] at g
  exact g

end TM17.Hatch
#print axioms TM17.Hatch.exhausted
#print axioms TM17.Hatch.failure
#print axioms TM17.Hatch.row
