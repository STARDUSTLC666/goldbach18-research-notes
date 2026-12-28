import RefillWheel
/-!
The long refill chooses one, two or three groups of eight cells.
A factor three is within the trial bound in at least one group.
-/
set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace TM17.Refill
open Split (trial)
variable (l r : Bits) {n p q e t : ℕ}

def row (n : ℕ) (x y : Bits) := entry (n-2) 2 0 x y
def signal (p q : ℕ) (x y : Bits) := gate q 0 (pre p x) y

theorem choose (sum : e+t+2=n) (lo : 2≤e) :
    Run1 machine (trial e t (false::l) (true::zero 2 r)) (row (n+1) l r) ∨
    (n%3≠0 ∧ Run1 machine (trial e t (false::l) (true::zero 2 r)) (signal n 1 l r)) := by
  have good {a j : ℕ} (pos : 1≤a) (hi : a≤e)
      (move : Go machine j (trial e t (false::l) (true::zero 2 r))
        (gate n a (false::l) (true::zero 2 r))) :
      Run1 machine (trial e t (false::l) (true::zero 2 r)) (row (n+1) l r) := by
    have j1 := back long pos (by omega : a+1≤n) (false::l) (true::zero 2 r)
    have j2 := restore long (by omega : 4≤n+1) l (true::zero 2 r)
    exact Run1.ofGo (by omega) ((move.plus j1).plus j2)
  by_cases div : n%3=0
  · obtain ⟨a,pos,hi,h⟩ := cap long (false::l) (true::zero 2 r) sum
      (by decide : 2≤3) (by omega) (Nat.dvd_iff_mod_eq_zero.mpr div)
    exact .inl (good pos hi h)
  obtain ⟨a,hi,h⟩ := anyCap (false::l) (true::zero 2 r) long sum
  by_cases z : a=0
  · subst a
    have x : Go machine 3 (gate n 0 (false::l) (true::zero 2 r)) (signal n 1 l r) := by rfl
    exact .inr ⟨div,Run1.ofGo (by omega) (h.plus x)⟩
  exact .inl (good (by omega) hi h)

theorem pulse (hp : 2≤p) (odd : q%2=1) :
    Run1 machine (signal p q l (zero 8 r)) (row (p+q+8) l r) ∨
    ((p+q+7)%3≠0 ∧ Run1 machine (signal p q l (zero 8 r)) (signal (p+q+7) 1 l r)) := by
  have x := stack l (zero 2 r) hp odd
  rcases choose l r (by omega : q+7+(p-2)+2=p+q+7) (by omega) with a|⟨m,a⟩
  · exact .inl (x.trans_run a.run)
  exact .inr ⟨m,x.trans_run a.run⟩

theorem recharge (hp : 2≤p) (odd : q%2=1) :
    Run1 machine (signal p q l (zero 24 r)) (row (p+q+8) l (zero 16 r)) ∨
    Run1 machine (signal p q l (zero 24 r)) (row (p+q+16) l (zero 8 r)) ∨
    Run1 machine (signal p q l (zero 24 r)) (row (p+q+24) l r) := by
  rcases pulse l (zero 16 r) hp odd with a|⟨x,a⟩
  · exact .inl a
  rcases pulse l (zero 8 r) (by omega : 2≤p+q+7) (by decide : 1%2=1) with b|⟨y,b⟩
  · exact .inr (.inl (a.trans_run b.run))
  rcases pulse l r (by omega : 2≤p+q+7+1+7) (by decide : 1%2=1) with c|⟨z,_⟩
  · exact .inr (.inr (a.trans_run (b.run.trans c.run)))
  omega

theorem primeReload {u k : ℕ} (hp : p.Prime) (hu : 2≤u) (hq : Nat.Prime (u+k))
    (odd : (u+k)%2=1) :
    Run1 machine (entry p u k l (zero 24 r)) (row (p+(u+k)+8) l (zero 16 r)) ∨
    Run1 machine (entry p u k l (zero 24 r)) (row (p+(u+k)+16) l (zero 8 r)) ∨
    Run1 machine (entry p u k l (zero 24 r)) (row (p+(u+k)+24) l r) := by
  obtain ⟨h,g⟩ := both long hp hu k l (zero 24 r)
  rw [h.zero.mpr hq] at g
  rcases recharge l r hp.two_le odd with a|a|a
  · exact .inl ((Run.ofGo g).trans_run1 a)
  · exact .inr (.inl ((Run.ofGo g).trans_run1 a))
  exact .inr (.inr ((Run.ofGo g).trans_run1 a))

end TM17.Refill
#print axioms TM17.Refill.choose
#print axioms TM17.Refill.pulse
#print axioms TM17.Refill.recharge
#print axioms TM17.Refill.primeReload

