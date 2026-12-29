import RungTime
/-! A concrete run with 1,024 consecutive successful rows, then a real
halt even though the next even number has a representation. -/
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 7200
namespace TM17.Rung

theorem advance {n p a : ℕ} (hp : 1≤p) (hi : p+2≤n) (hn : 6≤n) (ev : 2∣n)
    (h : Best n p a) :
    reaches table (candidate n p) (candidate (n+2) (a-1)) := by
  obtain ⟨k,path⟩ := complete hp hi hn ev
  cases path with
  | miss no => exact (no a h.1).elim
  | @hit _ _ b k g act tail =>
    have e := Nat.le_antisymm (g.2 a h.1) (h.2 b g.1)
    rwa [e]

def point (i : ℕ) := candidate (51206+2*i) (sol i-1)

theorem firstRow : reaches table (seed 51206) (point 1) := by
  have p : Nat.Prime (51206-3) := primeSound (x:=invL 0) (by decide +kernel)
  rw [point,show sol 1=51203 by decide +kernel]
  exact seedLift (by decide) (by decide) p

theorem everyStep {i : ℕ} (le : i<1024) :
    reaches table (point i) (point (i+1)) := by
  have h := rowBest le
  obtain ⟨lo,lt,pr,pr'⟩ := h.1
  have a := pr.two_le
  have high : sol i-1 + 2 ≤ 51206+2*i := by
    by_cases zero : i=0
    · rw [zero,show sol 0=51205 by decide +kernel]
    have prior := rowBest (show i-1<1024 by omega)
    rw [show i-1+1=i by omega] at prior
    have b := prior.1.2.2.2.two_le
    omega
  unfold point
  rw [show 51206+2*(i+1)=51206+2*i+2 by omega]
  exact advance (by omega) high (by omega) (by omega) h

theorem visits {i : ℕ} (lo : 1≤i) (hi : i≤1024) :
    reaches table (seed 51206) (point i) := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases e : i=0
    · subst i; exact firstRow
    exact (ih (by omega) (by omega)).trans (everyStep (by omega))

theorem fromSecond : Route 51208 51202 1023 := by
  apply (realizes (by decide) (by decide) (by decide) (by decide)).mpr
  have h := longestAt 1023 1 rfl
  rw [show sol 1=51203 by decide +kernel] at h
  exact h

theorem finalRow : reaches table (point 1024) (endConfig 53254) := by
  have path : Route 53254 18 0 :=
    (realizes (by decide) (by decide) (by decide) (by decide)).mpr (Longest.zero finalMiss)
  rw [point,show sol 1024=19 by decide +kernel]
  exact path.finish

theorem alarm :
    ∃ t, 53682896896000000≤t ∧
      run table (seed 51206) t=some (endConfig 53254) ∧ HaltAt (seed 51206) t := by
  obtain ⟨t,_,g⟩ := (visits (i:=1024) (by decide) le_rfl).trans finalRow
  have h : HaltAt (seed 51206) t := ⟨_,g,dead _ _ _⟩
  exact ⟨t,longRun h,g,h⟩

theorem represented : ∀ i : ℕ, i≤1024 → Has (51206+2*i) := by
  intro i hi
  by_cases lt : i<1024
  · obtain ⟨_,le,a,b⟩ := (rowBest lt).1
    exact ⟨_,_,a,b,by omega⟩
  rw [show i=1024 by omega]
  exact ⟨23,53231,by decide,primeSound (x:=38632) (by decide +kernel),rfl⟩

theorem blankMove (t : ℕ) :
    Go table (2+t) (vacant 0) (R 13 (zero t [true,true]) []) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    exact ih.plus (show Go table 1 (R 13 (zero t [true,true]) [])
      (R 13 (zero (t+1) [true,true]) []) from rfl)

theorem noBlank (t : ℕ) : ¬HaltAt (blank 0) t := by
  intro h
  have g := iterate_sound (blankMove t)
  rw [view_vacant] at g
  have := late h g
  omega

end TM17.Rung
#print axioms TM17.Rung.visits
#print axioms TM17.Rung.fromSecond
#print axioms TM17.Rung.alarm
#print axioms TM17.Rung.represented
#print axioms TM17.Rung.noBlank
