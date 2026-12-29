import ShiftCost
/-! Executable times. Stage k begins at n=10+2*k.
For an odd candidate 2*u+1, descent charges all unsuccessful tests.
A successful pair has one extra bounded divisor test for the row change. -/
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 7500
namespace TM17.Shift
open Split (testTime)

def missTime (p q : ℕ) := if p.Prime then rightTime p q else leftTime p + leftTime (p-1)
def winner (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | u+1 => if (2*u+3).Prime ∧ (n-(2*u+3)).Prime then 2*u+3 else winner n u
def spent (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | u+1 => if (2*u+3).Prime ∧ (n-(2*u+3)).Prime then 0
    else missTime (2*u+3) (n-(2*u+3)) + spent n u

def cut (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => if i+1 ∣ n then i else cut n i
def finish (n p : ℕ) := riseTime p (n-p) (cut n (n-p))
def num (k : ℕ) := 10+2*k
def rowTime (k : ℕ) :=
  spent (num k) (k+3) + finish (num k) (winner (num k) (k+3))
def start : ℕ → ℕ
  | 0 => 576
  | k+1 => start k + rowTime k
def trigger (k : ℕ) := start k + spent (num k) (k+3)

variable {p q n k : ℕ}

theorem cutOk (hq : 1≤q) : Factor n q (cut n q) := by
  induction q with
  | zero => omega
  | succ q ih =>
    rw [cut]
    split
    · exact ⟨by assumption,le_rfl,by intros;omega⟩
    rename_i fail
    have pos : 1≤q := by
      by_contra! lt
      rw [show q=0 by omega] at fail
      exact fail (one_dvd _)
    obtain ⟨a,b,h⟩ := ih pos
    refine ⟨a,by omega,?_⟩
    intro d lo hi
    by_cases e : d=q+1
    · rwa [e]
    exact h d lo (by omega)

theorem stepDown (hp : 3≤p) (odd : p%2=1) (hq : 3≤q)
    (fail : ¬(p.Prime ∧ q.Prime)) (l r : Bits) :
    Go table (missTime p q) (point p q l r) (point (p-2) (q+2) l r) := by
  unfold missTime
  split
  · rename_i pr
    exact failRight pr hp (by omega) (fun h => fail ⟨pr,h⟩) l r
  rename_i cp
  have big : 5≤p := by
    by_contra! small
    exact cp (by rw [show p=3 by omega];decide)
  have even : ¬(p-1).Prime := fun h =>
    (Nat.prime_def_lt'.mp h).2 2 (by omega) (by omega) (by omega)
  exact (failLeft (by omega : 2≤p) cp q l r).plus
    (failLeft (by omega : 2≤p-1) even (q+1) l r)

theorem timedScan (u : ℕ) (bound : 2*u+4≤n) (l r : Bits) :
    Best n (2*u+1) (winner n u) ∧
    Go table (spent n u) (here n (2*u+1) l r) (here n (winner n u) l r) := by
  induction u with
  | zero => rw [winner,spent]; exact ⟨⟨le_rfl,rfl,le_rfl,.inl rfl,by intros;omega⟩,Go.refl _ _⟩
  | succ u ih =>
    rw [show 2*(u+1)+1=2*u+3 by omega,winner,spent]
    split
    · rename_i good
      exact ⟨⟨by omega,by omega,le_rfl,.inr good,by intros;omega⟩,Go.refl _ _⟩
    rename_i miss
    obtain ⟨⟨lo,o,hi,hit,no⟩,path⟩ := ih (by omega)
    have step := stepDown (by omega : 3≤2*u+3) (by omega)
      (by omega : 3≤n-(2*u+3)) miss l r
    rw [show 2*u+3-2=2*u+1 by omega,show n-(2*u+3)+2=n-(2*u+1) by omega] at step
    refine ⟨⟨lo,o,by omega,hit,?_⟩,step.plus path⟩
    intro j low high oj
    by_cases e : j=2*u+3
    · rw [e];exact miss
    exact no j low (by omega) oj

theorem timedSearch (k : ℕ) (l r : Bits) :
    let n := num k
    let i := winner n (k+3)
    Best n (n-3) i ∧ (Gold n ↔ 1<i) ∧
    Go table (spent n (k+3)) (base n l r) (here n i l r) := by
  have hn : 10≤num k := by unfold num;omega
  have ev : 2∣num k := by unfold num;omega
  obtain ⟨a,b⟩ := timedScan (k+3) (by unfold num;omega : 2*(k+3)+4≤num k) l r
  rw [show 2*(k+3)+1=num k-3 by unfold num;omega] at a b
  unfold here at b
  rw [show num k-(num k-3)=3 by omega] at b
  refine ⟨a,?_,b⟩
  obtain ⟨lo,_,hi,good,no⟩ := a
  constructor
  · rintro ⟨p,q,e,hp,hq⟩
    obtain ⟨op,_,bp,bq⟩ := oddPair hp hq e (by omega) ev
    by_contra! small
    exact no p (by omega) (by omega) op ⟨hp,by rwa [show num k-p=q by omega]⟩
  intro ok
  have win := good.resolve_left (by omega)
  exact ⟨_,_,show winner (num k) (k+3)+(num k-winner (num k) (k+3))=num k by omega,win⟩

theorem timedAdvance (g : Gold (num k)) (l r : Bits) :
    Go table (rowTime k) (base (num k) l (more r)) (base (num (k+1)) l r) := by
  obtain ⟨h,e,t⟩ := timedSearch k l (more r)
  have win := h.2.2.2.1.resolve_left (by have := e.mp g; omega)
  let i := winner (num k) (k+3)
  have hi : i≤num k-3 := h.2.2.1
  have hn : 10≤num k := by unfold num;omega
  have eq : i+(num k-i)=num k := by omega
  have even : 2 ∣ num k := by unfold num;omega
  have f := cutOk (n:=num k) (by omega : 1≤num k-i)
  have pos : 0<cut (num k) (num k-i) := by
    by_contra! z
    exact f.2.2 2 (by omega) (by omega) even
  have s := riseAt (p:=i) (q:=num k-i) win.1 win.2 pos (by rwa [eq]) l r
  rw [eq,show num k-1=num (k+1)-3 by unfold num;omega] at s
  exact t.plus s

theorem atStart (prev : ∀ u<k, Gold (num u)) :
    run table two (start k)=some (row (num k) []) := by
  induction k with
  | zero => exact boot
  | succ k ih =>
    have h := iterate_sound (timedAdvance (prev k (by omega)) [] [])
    rw [padding] at h
    rw [start,run_add,ih (fun u l => prev u (by omega)),Option.bind_some]
    exact h

end TM17.Shift
#print axioms TM17.Shift.timedScan
#print axioms TM17.Shift.timedSearch
#print axioms TM17.Shift.timedAdvance
#print axioms TM17.Shift.atStart
