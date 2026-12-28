import RefillOrbit
/-! Exact case selection for certificates of particular trajectories. -/
set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace TM17.Refill
open Split (trial mark)
variable {p q n d e t : ℕ} (r : Bits)

theorem stopAt (sum : e+t+2=n) (lo : 2≤d) (hi : d≤e+1) (dvd : d ∣ n) :
    Run machine (trial e t [false] (true::zero 2 r)) (row (n+1) [] r) := by
  obtain ⟨i,pos,lt,x⟩ := cap long [false] (true::zero 2 r) sum lo hi dvd
  have y := back long pos (by omega : i+1≤n) [false] (true::zero 2 r)
  have z := restore long (by omega : 4≤n+1) [] (true::zero 2 r)
  exact Run.ofGo ((x.plus y).plus z)

theorem goOn (sum : e+t+2=n) (prime : n.Prime) :
    Run machine (trial e t [false] (true::zero 2 r)) (signal n 1 [] r) := by
  have past : ∀ d, e+1<d → d<n → ¬d ∣ n :=
    fun d a b => (Nat.prime_def_lt'.mp prime).2 d (by omega) b
  obtain ⟨i,hi,x⟩ := trials long e t n sum past [false] (true::zero 2 r)
  rw [hi.zero.mpr prime] at x
  have y : Go machine 3 (gate n 0 [false] (true::zero 2 r)) (signal n 1 [] r) := rfl
  exact Run.ofGo (x.plus y)

theorem hitRight (hp : p.Prime) (hq : 2≤q) (prime : q.Prime) :
    Run machine (entry p q 0 [] r) (signal p q [] r) := by
  obtain ⟨h,g⟩ := both long hp hq 0 [] r
  rw [h.zero.mpr prime] at g
  exact Run.ofGo g

theorem skipRight (hp : p.Prime) (hq : 2≤q) (bad : ¬q.Prime)
    (prime : (p+q+1).Prime) :
    Run machine (entry p q 0 [] (zero 2 r)) (signal (p+q+1) 1 [] r) := by
  obtain ⟨h,g⟩ := both long hp hq 0 [] (zero 2 r)
  have pos : 1≤mark q := Nat.one_le_iff_ne_zero.mpr (fun e => bad (h.zero.mp e))
  have j := join long [] (zero 2 r) hp.two_le pos h.proper.le
  have lo := hp.two_le
  exact (Run.ofGo (g.plus j)).trans (goOn r (by omega) prime)

theorem jumpMore (hp : 2≤p) (odd : q%2=1) (prime : (p+q+7).Prime) :
    Run machine (signal p q [] (zero 8 r)) (signal (p+q+7) 1 [] r) :=
  (stack [] (zero 2 r) hp odd).run.trans (goOn r (by omega) prime)

theorem jumpDone (hp : 2≤p) (odd : q%2=1)
    (lo : 2≤d) (hi : d≤q+8) (dvd : d ∣ p+q+7) :
    Run machine (signal p q [] (zero 8 r)) (row (p+q+8) [] r) :=
  (stack [] (zero 2 r) hp odd).run.trans (stopAt r (by omega) lo hi dvd)

theorem lower (hp : 2≤p) (bad : ¬p.Prime) (q : ℕ) :
    Run machine (entry p q 0 [] r) (entry (p-1) (q+1) 0 [] r) :=
  Run.ofGo (left long hp bad q 0 [] r)

end TM17.Refill
#print axioms TM17.Refill.skipRight
#print axioms TM17.Refill.jumpDone

