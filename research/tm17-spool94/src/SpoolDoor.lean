import SpoolRow
/-! O0 writes two cells and moves the separator. A left number of one
merges both fields. Only a single composite field on a bare tape halts. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
namespace TM17.Spool
open Split (mark testTime)
variable {p q n : ℕ}

def lip (p : ℕ) (l r : Bits) :=
  R (k:=17) 14 (false::back p l) (false::r)

theorem appendTwo (hp : 1≤p) (l r : Bits) :
    Go table 9 (lip p l (false::false::false::r)) (pair (p-1) 2 l r) := by
  obtain ⟨a,rfl⟩ : ∃ a,p=a+1 := ⟨p-1, by omega⟩
  rfl

theorem drain (q : ℕ) (l r : Bits) :
    Go table (q+7) (pair 1 q l r) (trial (q+3) l (false::r)) := by
  let u := true::true::false::l
  let v := false::false::r
  have a : Go table 7 (pair 1 q l r) (R 1 (false::false::u) (one q v)) := rfl
  have b := Go.sweepR (show act table 1 true=some (false,true,1) from rfl)
    q (false::false::u) v
  rw [rep_push,rep_push] at b
  exact (a.plus b).time (by omega)

def stop (n : ℕ) (l r : Bits) :=
  L (k:=17) 9 (false::l) (true::field n (false::r))
theorem dead (n : ℕ) (l r : Bits) :
    step table (view (stop n l r))=none := rfl

def endCost (q : ℕ) :=
  q+7+testTime (q+3)+(mark (q+3)+4+(q+3))+1

theorem terminal (bad : ¬(q+3).Prime) (l r : Bits) :
    Go table (endCost q) (pair 1 q (false::l) r) (stop (q+3) l r) := by
  obtain ⟨ha,le⟩ := positive (by omega) bad
  have g := ((drain q (false::l) r).plus
    (test (n:=q+3) (by omega) (false::l) (false::r)).2).plus
      (outside ha le (false::l) r)
  exact g.plus (show Go table 1 (L 15 (false::false::l) (field (q+3) (false::r)))
    (stop (q+3) l r) from rfl)

theorem exhaust (hn : 4≤n) (ev : 2∣n) (bad : ¬Has n) (l r : Bits) :
    ∃ t, Go table t (pair (n-2) 2 (false::l) r) (stop (n+2) l r) := by
  have comp : ¬(n-1+3).Prime := by
    intro h
    have := h.eq_two_or_odd
    omega
  rcases full hn (false::l) r with ⟨yes,_⟩|⟨_,_,t,g⟩
  · exact (bad yes).elim
  rw [show n-2+2-1=n-1 by omega] at g
  have path := g.plus (terminal comp l r)
  rw [show n-1+3=n+2 by omega] at path
  exact ⟨_,path⟩

theorem singletonPrime (hp : p.Prime) (l r : Bits) :
    Go table (testTime p+1) (trial p l (false::r)) (lip p l r) := by
  have t := test hp.two_le l (false::r)
  have g := t.2
  rw [t.1.zero.mpr hp] at g
  exact g.plus (show Go table 1 (gate p 0 l (false::r)) (lip p l r) from rfl)

theorem lipPad (p : ℕ) (l : Bits) :
    view (lip p l [])=view (lip p l [false,false,false]) := by
  refine Prod.ext rfl ?_
  funext i
  cases i with
  | negSucc => rfl
  | ofNat i =>
    cases i with
    | zero => rfl
    | succ i =>
      change ([] : Bits)[i]?.getD false=([false,false,false] : Bits)[i]?.getD false
      exact (allZero_nil i).trans
        ((allZero_cons (allZero_cons (allZero_cons allZero_nil))) i).symm

theorem push (hp : 1≤p) (l : Bits) :
    run table (view (lip p l [])) 9 = some (view (pair (p-1) 2 l [])) := by
  rw [lipPad]
  exact iterate_sound (appendTwo hp l [])

theorem backSix (l : Bits) :
    reaches table (view (lip 2 l [])) (view (pair 4 2 l [])) := by
  have path := ((drain 2 l []).plus (singletonPrime (p:=5) (by decide) l []))
  have a : reaches table (view (lip 2 l [])) (view (pair 1 2 l [])) :=
    ⟨9,by omega,push (p:=2) (by omega) l⟩
  exact (a.trans (show reaches table (view (pair 1 2 l [])) (view (lip 5 l []))
    from ⟨_,by omega,iterate_sound path⟩)).trans ⟨9,by omega,push (p:=5) (by omega) l⟩

end TM17.Spool
#print axioms TM17.Spool.exhaust
#print axioms TM17.Spool.push
#print axioms TM17.Spool.backSix
