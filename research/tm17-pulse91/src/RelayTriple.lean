import RelayPair
import RestartCount
/-! The middle field remains even. An odd prime in the first field
moves two cells to the third field, and any other odd candidate moves
two to the middle. When only 1 remains, the first two are joined. -/
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 6000
namespace TM17.Relay
open Restart (count)
variable {p q : ℕ}

def mergeTime : ℕ → ℕ → ℕ
  | k+5, m => if (k+3).Prime then countTime (k+3) m + mergeTime (k+3) m
    else leftTime (k+3) + mergeTime (k+3) (m+2)
  | _, m => 16+(m+1+2+5)

theorem merge {m : ℕ} (hp : 3≤p) (odd : p%2=1) (hm : 4≤m) (even : 2∣m)
    (z : ℕ) (l r : Bits) :
    Go table (mergeTime p m) (triple (p-2) m z l r)
      (pair (p+m-2-2*count p) (z+2+2*count p) l r) := by
  induction p using Nat.strong_induction_on generalizing m z with
  | ind p ih =>
    by_cases base : p=3
    · subst p
      rw [show count 3=0 by decide,show 3+m-2-2*0=m+1 by omega,
        show z+2+2*0=z+2 by omega]
      exact closeThird m z l r
    obtain ⟨k,rfl⟩ : ∃ k,p=k+5 := ⟨p-5,by omega⟩
    rw [mergeTime,count]
    by_cases pr : (k+3).Prime
    · rw [ite_eq_left pr,ite_eq_left pr]
      have bad : ¬m.Prime := fun e => (Nat.prime_def_lt'.mp e).2 2
        (by omega) (by omega) even
      have g := badMiddle pr (by omega) bad z l r
      have h := ih (k+3) (by omega) (by omega) (by omega) hm even (z+2)
      rw [show k+5+m-2-2*(count (k+3)+1)=k+3+m-2-2*count (k+3) by omega,
        show z+2+2*(count (k+3)+1)=z+2+2+2*count (k+3) by omega]
      exact g.plus h
    · rw [ite_eq_right pr,ite_eq_right pr,Nat.add_zero (count (k+3))]
      have g := badLeft (by omega) pr m l (field z (false::r))
      have h := @ih (k+3) (by omega) (m+2) (by omega) (by omega) (by omega) (by omega) z
      rw [show k+5+m-2-2*count (k+3)=k+3+(m+2)-2-2*count (k+3) by omega]
      exact g.plus h

def advanceTime (p q : ℕ) := makeTime p q + mergeTime p (q+1)

theorem advanceExact (hp : 3≤p) (hq : 3≤q) (pr : p.Prime) (qr : q.Prime) (l r : Bits) :
    Go table (advanceTime p q) (pair p q l (false::false::r))
      (pair (p+q-1-2*count p) (3+2*count p) l r) := by
  have x := (Nat.prime_def_lt'.mp pr).2 2 (by omega) (by omega)
  have y := (Nat.prime_def_lt'.mp qr).2 2 (by omega) (by omega)
  have h := merge (p:=p) (m:=q+1) hp (by omega) (by omega) (by omega) 1 l r
  rw [show p+(q+1)-2=p+q-1 by omega] at h
  exact (accepted pr qr l r).plus h

theorem advance (hp : 3≤p) (hq : 3≤q) (pr : p.Prime) (qr : q.Prime) (l r : Bits) :
    Run1 table (pair p q l (false::false::r))
      (pair (p+q-1-2*count p) (3+2*count p) l r) :=
  Run1.ofGo (by unfold advanceTime makeTime;omega) (advanceExact hp hq pr qr l r)

end TM17.Relay
#print axioms TM17.Relay.merge
#print axioms TM17.Relay.advanceExact
#print axioms TM17.Relay.advance
