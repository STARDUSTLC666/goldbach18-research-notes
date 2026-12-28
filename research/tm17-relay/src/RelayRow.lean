import RelayGuard
/-! The two exits are uniform in the remaining Q1 instruction. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace TM17.Relay
variable {p q n : ℕ}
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

variable (o : Hole)
theorem move (hp : 3≤p) (hq : 2≤q) (bad : ¬(p.Prime ∧ q.Prime)) (l : Bits) :
    ∃ t, 0<t ∧ ∀ r, Go (table o) t (pair p q l r) (pair (p-1) (q+1) l r) := by
  by_cases a : p.Prime
  · exact ⟨rightTime p q,by unfold rightTime;omega,
      fun r => rightComposite o hp a hq (fun b => bad ⟨a,b⟩) l r⟩
  exact ⟨leftTime p q,by unfold leftTime;omega,fun r => leftComposite o hp a q l r⟩

theorem find (hp : 2≤p) (hq : 2≤q) (l : Bits) (h : Remaining p q) :
    ∃ a b, a.Prime ∧ b.Prime ∧ a+b=p+q ∧ q≤b ∧
      (∀ x y : ℕ, x.Prime → y.Prime → x+y=p+q → q≤y → x≤a) ∧
      ∃ t, 0<t ∧ ∀ r, Go (table o) t (pair p q (false::l) r) (accepted a b (false::l) r) := by
  induction p using Nat.strong_induction_on generalizing q with
  | ind p ih =>
    by_cases good : p.Prime ∧ q.Prime
    · exact ⟨p,q,good.1,good.2,rfl,le_rfl,by intros;omega,
        bothTime p q,by unfold bothTime;omega,fun r => doublePrime o good.1 good.2 (false::l) r⟩
    have large : 3≤p := by
      by_contra! small
      obtain ⟨a,b,ha,hb,e,le⟩ := h
      have := ha.two_le
      exact good ⟨(show a=p by omega) ▸ ha,(show b=q by omega) ▸ hb⟩
    obtain ⟨a,b,ha,hb,e,le,best,path⟩ :=
      ih (p-1) (by omega) (q:=q+1) (by omega) (by omega) ((remove hp good).mp h)
    refine ⟨a,b,ha,hb,by omega,by omega,?_,?_⟩
    · intro x y hx hy eq gt
      apply best x y hx hy (by omega)
      by_contra! low
      exact good ⟨(show x=p by omega) ▸ hx,(show y=q by omega) ▸ hy⟩
    obtain ⟨i,pos,first⟩ := move o large hq good (false::l)
    obtain ⟨j,_,second⟩ := path
    exact ⟨i+j,by omega,fun r => (first r).plus (second r)⟩

theorem failRow (hp : 2≤p) (hq : 2≤q) (l : Bits) (h : ¬Remaining p q) :
    ∃ t, 0<t ∧ ∀ r, Go (table o) t (pair p q (false::l) r) (lost (p+q-2) l r) := by
  induction p using Nat.strong_induction_on generalizing q with
  | ind p ih =>
    have bad : ¬(p.Prime ∧ q.Prime) := fun g => h ⟨p,q,g.1,g.2,rfl,le_rfl⟩
    by_cases small : p=2
    · subst p
      rw [show 2+q-2=q by omega]
      exact ⟨bothTime 2 q + Split.mark q + (q+6) + (2*q+26),by omega,fun r =>
        rejectedTwo o hq (fun hq' => bad ⟨by decide,hq'⟩) l r⟩
    have later := ih (p-1) (by omega) (q:=q+1) (by omega) (by omega)
      (fun a => h ((remove hp bad).mpr a))
    rw [show p-1+(q+1)=p+q by omega] at later
    obtain ⟨i,pos,first⟩ := move o (by omega : 3≤p) hq bad (false::l)
    obtain ⟨j,_,second⟩ := later
    exact ⟨i+j,by omega,fun r => (first r).plus (second r)⟩

def input (n : ℕ) (l r : Bits) := pair (n-2) 2 (false::l) r

theorem start (hn : 4≤n) : Remaining (n-2) 2 ↔ Has n := by
  constructor
  · rintro ⟨a,b,ha,hb,eq,_⟩
    exact ⟨a,b,ha,hb,by omega⟩
  · rintro ⟨a,b,ha,hb,eq⟩
    exact ⟨a,b,ha,hb,by omega,hb.two_le⟩

theorem success (hn : 4≤n) (h : Has n) (l : Bits) :
    ∃ a b, a.Prime ∧ b.Prime ∧ a+b=n ∧
      (∀ x y : ℕ, x.Prime → y.Prime → x+y=n → x≤a) ∧
      ∃ t, 0<t ∧ ∀ r, Go (table o) t (input n l r) (accepted a b (false::l) r) := by
  obtain ⟨a,b,ha,hb,eq,_,best,path⟩ :=
    find o (p:=n-2) (q:=2) (by omega) (by decide) l ((start hn).mpr h)
  exact ⟨a,b,ha,hb,by omega,fun x y hx hy e => best x y hx hy (by omega) hy.two_le,path⟩

theorem failure (hn : 4≤n) (h : ¬Has n) (l : Bits) :
    ∃ t, 0<t ∧ ∀ r, Go (table o) t (input n l r) (lost (n-2) l r) := by
  have g := failRow o (p:=n-2) (q:=2) (by omega) (by decide) l
    (fun a => h ((start hn).mp a))
  rw [show n-2+2-2=n-2 by omega] at g
  exact g

end TM17.Relay
#print axioms TM17.Relay.success
#print axioms TM17.Relay.failure
