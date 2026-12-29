import Cascade
/-! A genuine previous row, not a simulated input, supplies the other
occurrence of the block. No counterexample is assumed to exist. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace TM16.Bridge
open ZeroStart S

theorem reachPast {n : ℕ} (h : Least n) (m : ℕ) (lo : 8 ≤ m) (hi : m < n)
    (ev : Even m) : Path observe blank (row m) ∧ HasPair m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    have good : HasPair m := by
      by_contra b
      exact absurd (h.2 m ⟨by omega,ev,fun p q a c e => b ⟨p,q,a,c,e⟩⟩) (by omega)
    refine ⟨?_,good⟩
    by_cases b : m=8
    · subst m
      exact ⟨_,openRow⟩
    obtain ⟨k,eq⟩ := ev
    have prev : Even (m-2) := ⟨k-1,by omega⟩
    obtain ⟨past,ok⟩ := ih (m-2) (by omega) (by omega) (by omega) prev
    rcases visit _ (by omega) prev with ⟨e,_⟩|⟨_,go⟩
    · exact (e ok).elim
    rw [show m-2+2=m by omega] at go
    exact past.trans go

theorem priorPoint (m : ℕ) (lo : 8 ≤ m) (ev : Even m) (pair : HasPair m)
    (past : Path observe blank (row m)) :
    ∃ u, Cascade u (m-3) ∧ iter observe blank (u+1)=some (row (m+2)) := by
  rcases sweep m (m-4) 4 [] [false,false] (by omega) (by omega) (by omega) with
      ⟨h,_⟩|⟨p,q,hp,_,a,b,eq,path⟩
  · exact (h ((covers m lo ev).mp pair)).elim
  have x := thirds (by omega : 6 ≤ m) ev a b eq
  rw [←padRow m] at past
  have aux := auxiliary p q [] [] hp x.2.1 x.2.2.1 (by rw [eq];exact ev)
  rw [eq] at aux
  obtain ⟨t,u⟩ := past.trans (liftPath (path.trans aux))
  obtain ⟨endZ,v⟩ := cascadeFrom t (m-3) (block 2 []) (by omega) u
  refine ⟨_,v,?_⟩
  have move : iter watch (strip (m-3) [] (block 2 [])) 1=
      some (point (m+2-4) 4 [] []) := by
    unfold point
    rw [show m+2-4-1=m-3 by omega]
    rfl
  exact endZ.go move

theorem bothPoints {n t : ℕ} (h : Least n) (a : First t) :
    Cascade t (n-2) ∧ ∃ u, u+n ≤ t ∧ Cascade u (n-5) := by
  have big := large h.1
  obtain ⟨k,e⟩ := h.1.2.1
  have even : Even (n-2) := ⟨k-1,by omega⟩
  obtain ⟨past,pair⟩ := reachPast h (n-2) (by omega) (by omega) even
  obtain ⟨u,x,b⟩ := priorPoint _ (by omega) even pair past
  rw [show n-2+2=n by omega] at b
  rcases sweep n (n-4) 4 [] [false,false] (by omega) (by omega) (by omega) with
      ⟨_,path⟩|⟨p,q,_,_,hp,hq,eq,_⟩
  · have start : Path observe (row n) (view (settle 0 (n-3) [] [false,false])) := by
      rw [←padRow]
      exact liftPath path
    obtain ⟨d,move⟩ := start
    obtain ⟨fin,c⟩ := cascadeFrom (u+1+d) (n-2) [false,false] (by omega)
      (followed b move)
    have last : iter observe blank (u+1+d+(n-2)+11)=some (terminal n) := by
      unfold terminal
      rw [show n-3+1=n-2 by omega]
      exact fin
    have eq := stopTime ((firstIff t).mp a)
      ⟨_,last,(observed _).mpr (failureSignal n (by omega))⟩
    rw [eq]
    exact ⟨c,u,by omega,by rwa [show n-5=n-2-3 by omega]⟩
  · exact (h.1.2.2 p q hp hq eq).elim

end TM16.Bridge
#print axioms TM16.Bridge.bothPoints
