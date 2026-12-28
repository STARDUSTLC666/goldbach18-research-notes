import Jump77
/-!
Every left value decreases after each complete trial, even across a
successful crossing. The seven fillings halt at E1 on every sufficiently
padded even row starting at p ≥ 3. This is a limitation on these tables.
-/
set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace TM17.Recover.Flex
variable {slot : Slot} (l : Bits) {n p u k : ℕ}

theorem drain (h : Seven slot) (hp : 3≤p) (hu : 1≤u) (hq : 2≤u+k)
    (even : (p+(u+k))%2=0) (r : Bits) :
    Failed slot (entry p u k l (zero (2*p) r)) := by
  induction p using Nat.strong_induction_on generalizing u k r with
  | ind p ih =>
    by_cases prime : p.Prime
    · have po := prime.eq_two_or_odd
      have odd : (u+k)%2=1 := by omega
      have big : 3≤u+k := by omega
      by_cases good : 2≤u ∧ Nat.Prime (u+k)
      · rw [show 2*p=4+2*(p-2) by omega]
        unfold zero
        rw [←rep_add]
        refine prepend slot (win slot prime good.1 good.2 l (zero 2 (zero (2*(p-2)) r))) ?_
        by_cases endNow : p=3
        · subst p;exact stopThree l _ h big odd
        have jump := bridge l (zero (2*(p-2)) r) h (by omega : 4≤p) big odd
        obtain ⟨z,t,s,b⟩ := ih (p-2) (by omega) (u:=1) (k:=u+k+5)
          (by omega) (by decide) (by omega) (by omega) r
        exact ⟨z,jump.run.trans t,s,b⟩
      by_cases endNow : p=3
      · subst p
        by_cases tiny : u=1
        · subst u;exact thinThree slot l _ (by omega)
        exact rightThree slot l _ (by omega) (fun hp => good ⟨by omega,hp⟩)
      have next := ih (p-2) (by omega) (u:=1) (k:=u+k+1)
        (by omega) (by decide) (by omega) (by omega) (zero 4 r)
      unfold zero at next
      rw [rep_add,show 2*(p-2)+4=2*p by omega] at next
      by_cases tiny : u=1
      · subst u
        rw [show 1+k+1=k+2 by omega] at next
        exact prepend slot (thin slot prime (by omega) (by omega) _ _) next
      exact prepend slot (right slot prime (by omega) (by omega)
        (fun hp => good ⟨by omega,hp⟩) _ _) next
    have ge : 4≤p := by
      by_contra! small
      obtain rfl : p=3 := by omega
      exact prime (by decide)
    have next := ih (p-1) (by omega) (u:=u+1) (k:=k)
      (by omega) (by omega) (by omega) (by omega) (zero 2 r)
    unfold zero at next
    rw [rep_add,show 2*(p-1)+2=2*p by omega] at next
    exact prepend slot (left slot (by omega) prime _ _ _ _) next

theorem rowDrains (h : Seven slot) (lo : 6≤n) (even : n%2=0) (r : Bits) :
    Failed slot (beginRow l (zero (2*(n-2)-2) r) n) := by
  have g := drain l (p:=n-2) (u:=2) (k:=0) h
    (by omega) (by decide) (by decide) (by omega) r
  rw [show 2*(n-2)=2+(2*(n-2)-2) by omega] at g
  unfold zero at g
  rw [←rep_add] at g
  exact g

end TM17.Recover.Flex
#print axioms TM17.Recover.Flex.drain
#print axioms TM17.Recover.Flex.rowDrains

namespace TM17.Recover.Flex

theorem zeroPad (l : Bits) (n m : ℕ) :
    view (beginRow l [] n) = view (beginRow l (zero m []) n) := by
  apply Prod.ext
  · rfl
  funext i
  cases i with
  | negSucc j => rfl
  | ofNat j =>
    cases j with
    | zero => rfl
    | succ j =>
      cases j with
      | zero => rfl
      | succ j =>
        cases j with
        | zero => rfl
        | succ i =>
          have a := allZero_zero 4 allZero_nil i
          have b := allZero_zero 4 (allZero_zero m allZero_nil) i
          exact a.trans b.symm

/-- A statement directly in the transition semantics. The right
exterior is blank and the left exterior is unrestricted. -/
theorem eventual {slot : Slot} {n : ℕ} (l : Bits)
    (h : Seven slot) (lo : 6≤n) (even : n%2=0) :
    ∃ t y, run (table slot) (view (beginRow l [] n)) t=some y ∧
      step (table slot) y=none ∧ y.1=4 ∧ y.2 0=true := by
  obtain ⟨x,⟨t,g⟩,hs,hb⟩ := rowDrains l h lo even []
  rw [zeroPad l n (2*(n-2)-2)]
  refine ⟨t,_,iterate_sound g,?_,hs,hb⟩
  obtain ⟨s,x,v,y⟩ := x
  dsimp only at hs hb
  subst s;subst v;rfl

end TM17.Recover.Flex
#print axioms TM17.Recover.Flex.eventual

