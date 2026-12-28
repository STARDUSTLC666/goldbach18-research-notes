import Cross77
/-!
Exact predicate for the continuation after a successful crossing.
The inductions specialize RecoverFront.clearTo and RecoverStop.down
to a starting point with a prime two places ahead of the left value.
-/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace TM17.Recover.Flex

def TailPair (P n : ℕ) : Prop :=
  ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b=n ∧ a≤P ∧ ¬(a+2).Prime

variable (slot : Slot) (l r : Bits) {n P a b p u k q : ℕ}

theorem goTail (pa : a.Prime) (pb : b.Prime) (a3 : 3≤a)
    (safe : ¬(a+2).Prime) (large : a≤p) (eq : p+(u+k)=a+b)
    (one : 1≤u) (two : 2≤u+k) (sparse : u=1 → (p+2).Prime) :
    Found slot l r (a+b) (entry p u k l (false::false::r)) := by
  induction p using Nat.strong_induction_on generalizing u k with
  | ind p ih =>
    by_cases prime : p.Prime
    · by_cases full : 2≤u ∧ Nat.Prime (u+k)
      · exact ⟨p,u+k,prime,full.2,eq,Run1.ofGo (by omega) (win slot prime full.1 full.2 l r)⟩
      have strict : a<p := by
        by_contra! le
        obtain rfl : p=a := by omega
        rw [show u+k=b by omega] at full
        exact safe (sparse (by by_contra h;exact full ⟨by omega,pb⟩))
      have z := prime.eq_two_or_odd
      have e := pa.eq_two_or_odd
      have g := ih (p-2) (by omega) (u:=1) (k:=u+k+1) (by omega) (by omega)
        (by decide) (by omega) (fun _ => by rwa [show p-2+2=p by omega])
      by_cases tiny : u=1
      · subst u
        rw [show 1+k+1=k+2 by omega] at g
        exact foundBefore slot l r (thin slot prime (by omega) (by omega) _ _) g
      exact foundBefore slot l r (right slot prime (by omega) (by omega)
        (fun h => full ⟨by omega,h⟩) _ _) g
    have strict : a<p := lt_of_le_of_ne large (by rintro rfl;contradiction)
    have g := ih (p-1) (by omega) (u:=u+1) (k:=k) (by omega) (by omega)
      (by omega) (by omega) (by intros;omega)
    exact foundBefore slot l r (left slot (by omega) prime _ _ _ _) g

theorem stopTail (no : ¬TailPair P n) (p3 : 3≤p) (le : p≤P)
    (eq : p+(u+k)=n) (one : 1≤u) (two : 2≤u+k)
    (prev : ¬(p+1).Prime) (last : (p+2).Prime → u=1) :
    Failed slot (entry p u k l r) := by
  induction p using Nat.strong_induction_on generalizing u k with
  | ind p ih =>
    by_cases hp : p.Prime
    · have miss : 2≤u → ¬Nat.Prime (u+k) := by
        intro full hq
        exact no ⟨_,_,hp,hq,eq,le,fun h => by have := last h;omega⟩
      by_cases small : p=3
      · subst p
        by_cases thinU : u=1
        · subst u;exact thinThree slot l r (by omega)
        exact rightThree slot l r (by omega) (miss (by omega))
      have odd := hp.eq_two_or_odd
      have prev' : ¬(p-2+1).Prime := by
        intro h
        have := h.eq_two_or_odd
        omega
      have g := ih (p-2) (by omega) (u:=1) (k:=u+k+1) (by omega) (by omega) (by omega)
        (by decide) (by omega) prev' (fun _ => rfl)
      by_cases tiny : u=1
      · subst u
        rw [show 1+k+1=k+2 by omega] at g
        exact prepend slot ((thin slot hp (by omega) (by omega) _ _)) g
      exact prepend slot (right slot hp (by omega) (by omega) (miss (by omega)) _ _) g
    have lo : 4≤p := by
      by_contra! small
      obtain rfl : p=3 := by omega
      exact hp (by decide)
    have g := ih (p-1) (by omega) (u:=u+1) (k:=k) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by rwa [show p-1+1=p by omega])
      (fun h => (prev (by rwa [show p+1=p-1+2 by omega])).elim)
    exact prepend slot (left slot (by omega) hp _ _ _ _) g

theorem passTail (hp : p.Prime) (lo : 5≤p) (hq : 3≤q) (odd : q%2=1)
    (pair : TailPair (p-2) (p+q+4)) :
    Found slot l r (p+q+4) (entry (p-2) 1 (q+5) l (false::false::r)) := by
  obtain ⟨i,j,pi,pj,e,le,safe⟩ := pair
  have op := hp.eq_two_or_odd
  have oi := pi.eq_two_or_odd
  have oj := pj.eq_two_or_odd
  have t := pi.two_le
  rw [←e]
  exact goTail slot l r pi pj (by omega) safe le (by omega)
    (by decide) (by omega) (fun _ => by rwa [show p-2+2=p by omega])

theorem failTail (hp : p.Prime) (lo : 5≤p)
    (miss : ¬TailPair (p-2) (p+q+4)) :
    Failed slot (entry (p-2) 1 (q+5) l r) := by
  have op := hp.eq_two_or_odd
  exact stopTail slot l r miss (by omega) le_rfl (by omega) (by decide) (by omega)
    (fun h => by have := h.eq_two_or_odd;omega) (fun _ => rfl)

theorem tailExact (hp : p.Prime) (lo : 5≤p) (hq : 3≤q) (odd : q%2=1) :
    let z := entry (p-2) 1 (q+5) l (false::false::r)
    (Finish z 16 ↔ TailPair (p-2) (p+q+4)) ∧
      (Finish z 4 ↔ ¬TailPair (p-2) (p+q+4)) := by
  let z := entry (p-2) 1 (q+5) l (false::false::r)
  have yes (h : TailPair (p-2) (p+q+4)) : Finish z 16 := by
    obtain ⟨a,b,_,_,_,t,_,g⟩ := passTail none l r hp lo hq odd h
    exact ⟨t,_,iterate_sound g,rfl,rfl⟩
  have no (h : ¬TailPair (p-2) (p+q+4)) : Finish z 4 := by
    obtain ⟨x,⟨t,g⟩,hs,hb⟩ := failTail none l (false::false::r) hp lo h
    refine ⟨t,_,iterate_sound g,?_,hs⟩
    obtain ⟨s,x,v,y⟩ := x
    dsimp only at hs hb
    subst s;subst v;rfl
  have ne : (16 : Fin 17) ≠ 4 := by decide
  exact ⟨⟨fun h => Classical.byContradiction fun d => ne (oneExit _ _ _ h (no d)),yes⟩,
    ⟨fun h g => ne (oneExit _ _ _ (yes g) h),no⟩⟩

end TM17.Recover.Flex
#print axioms TM17.Recover.Flex.passTail
#print axioms TM17.Recover.Flex.failTail
#print axioms TM17.Recover.Flex.tailExact

