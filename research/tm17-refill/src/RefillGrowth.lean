import RefillBoot
/-!
All exits on the A-starting 1LL table can be continued. This also
pinpoints its flaw. A rejected right composite causes the table to
start a larger row, even when more candidates on the old row remain.
-/
set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace TM17.Refill
open Split (mark)
variable (l r : Bits) {n p q : ℕ}

def Delta (d : ℕ) : Prop :=
  d=2 ∨ d=8 ∨ d=10 ∨ d=16 ∨ d=18 ∨ d=24 ∨ d=26

def Progress (n : ℕ) (x : Tape 17) : Prop :=
  ∃ d, Delta d ∧ Run1 machine x (row (n+d) l (zero (26-d) r))

theorem wrongTurn (hp : p.Prime) (hq : 2≤q) (bad : ¬q.Prime) :
    Progress l r (p+q) (entry p q 0 l (zero 26 r)) := by
  obtain ⟨h,g⟩ := both long hp hq 0 l (zero 26 r)
  have pos : 1≤mark q := Nat.one_le_iff_ne_zero.mpr (fun e => bad (h.zero.mp e))
  have x := g.plus (join long l (zero 26 r) hp.two_le pos h.proper.le)
  have hp2 := hp.two_le
  rcases choose l (zero 24 r) (by omega : q+1+(p-2)+2=p+q+1) (by omega) with a|⟨_,a⟩
  · exact ⟨2,by unfold Delta;omega,(Run.ofGo x).trans_run1 a⟩
  have m := (Run.ofGo x).trans_run1 a
  rcases recharge l r (by omega : 2≤p+q+1) (by decide : 1%2=1) with b|b|b
  · exact ⟨10,by unfold Delta;omega,m.trans_run b.run⟩
  · exact ⟨18,by unfold Delta;omega,m.trans_run b.run⟩
  exact ⟨26,by unfold Delta;omega,m.trans_run b.run⟩

theorem advance (hp : 3≤p) (hq : 2≤q) (even : (p+q)%2=0) :
    Progress l r (p+q) (entry p q 0 l (zero 26 r)) := by
  induction p using Nat.strong_induction_on generalizing q with
  | ind p ih =>
    by_cases prime : p.Prime
    · by_cases primeQ : q.Prime
      · have po := prime.eq_two_or_odd
        rcases primeReload l (zero 2 r) prime hq (k:=0) primeQ (by omega) with a|a|a
        · exact ⟨8,by unfold Delta;omega,a⟩
        · exact ⟨16,by unfold Delta;omega,a⟩
        exact ⟨24,by unfold Delta;omega,a⟩
      exact wrongTurn l r prime hq primeQ
    have four : 4≤p := by
      by_contra! u
      obtain rfl : p=3 := by omega
      exact prime (by decide)
    have g := left long (by omega : 2≤p) prime q 0 l (zero 26 r)
    have z := ih (p-1) (by omega) (q:=q+1) (by omega) (by omega) (by omega)
    rw [show p-1+(q+1)=p+q by omega] at z
    obtain ⟨d,u,m⟩ := z
    exact ⟨d,u,(Run.ofGo g).trans_run1 m⟩

theorem padding (n m : ℕ) : view (row n l []) = view (row n l (zero m [])) := by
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
          have a := allZero_zero 2 allZero_nil i
          have b := allZero_zero 2 (allZero_zero m allZero_nil) i
          exact a.trans b.symm

theorem nextRow (large : 6≤n) (even : n%2=0) :
    ∃ d, Delta d ∧ reaches machine (view (row n l [])) (view (row (n+d) l [])) := by
  have g := advance l [] (by omega : 3≤n-2) (by decide : 2≤2) (by omega)
  rw [show n-2+2=n by omega] at g
  obtain ⟨d,h,u⟩ := g
  refine ⟨d,h,?_⟩
  rw [padding l n 26,padding l (n+d) (26-d)]
  exact u.reaches

theorem unbounded (j : ℕ) :
    ∃ n t, 28+2*j≤n ∧ n≤28+26*j ∧ n%2=0 ∧ 5571+j≤t ∧
      run machine (blank 0) t=some (view (row n [] [])) := by
  induction j with
  | zero =>
    refine ⟨28,5571,by decide,by decide,by decide,by decide,?_⟩
    rw [padding [] 28 26]; exact fromZero
  | succ j ih =>
    obtain ⟨n,t,lo,hi,ev,ti,g⟩ := ih
    obtain ⟨d,h,u,pos,m⟩ := nextRow [] (by omega) ev
    unfold Delta at h
    refine ⟨n+d,t+u,by omega,by omega,by omega,by omega,?_⟩
    rw [run_add,g,Option.bind_some]; exact m

theorem forever (t : ℕ) : run machine (blank 0) t≠none := by
  obtain ⟨n,u,_,_,_,large,h⟩ := unbounded t
  intro stop
  rw [show u=t+(u-t) by omega,run_add,stop] at h
  contradiction
end TM17.Refill
#print axioms TM17.Refill.wrongTurn
#print axioms TM17.Refill.advance
#print axioms TM17.Refill.nextRow
#print axioms TM17.Refill.unbounded
#print axioms TM17.Refill.forever

