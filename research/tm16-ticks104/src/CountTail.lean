import CountClock
/-! Omission of later row headers. A bare sequence of unary gaps
cannot act as independent fresh search rows in this particular table. -/
set_option autoImplicit false
set_option maxHeartbeats 2700000
namespace TM17.Three.Count
open Split (testTime)
variable {p q n t : ℕ} {xs : List ℕ}

def bare : List ℕ → Bits
  | [] => []
  | x::ys => gap x (bare ys)

def validTail (xs : List ℕ) := ∀ x∈xs, 2≤x
def cleanTail (xs : List ℕ) := ∀ x∈xs, Nat.Prime x
def probePrime (x : ℕ) := x+3+testTime x+1

theorem nextPrime (hp : p.Prime) (l r : Bits) :
    Go table (probePrime p) (start l (gap p r)) (start (gap p l) r) := by
  have g := (preload hp.two_le l r).plus (test hp.two_le l r).2
  rw [(test hp.two_le l r).1.zero.mpr hp] at g
  have st : Go table 1 (gate p 0 l r) (start (gap p l) r) := rfl
  exact g.plus st

theorem returnTail (v : validTail xs) (bad : ¬cleanTail xs) :
    ∃ i, ∀ l, Go table i (start l (bare xs)) (L 9 l (true::bare xs)) := by
  induction xs with
  | nil => exact False.elim (bad (by simp [cleanTail]))
  | cons p xs ih =>
    by_cases h : p.Prime
    · have fail : ¬cleanTail xs := by
        intro ok
        apply bad
        intro n hn
        rcases List.mem_cons.mp hn with rfl|mem
        · exact h
        exact ok _ mem
      obtain ⟨i,back⟩ := ih (fun x hx => v x (List.mem_cons_of_mem _ hx)) fail
      exact ⟨probePrime p+i+crossTime p,fun l =>
        ((nextPrime h l (bare xs)).plus (back _)).plus (cross p l (bare xs))⟩
    exact ⟨extra p,fun l => bounce (v _ (by simp)) h l _⟩

theorem passTail (ok : cleanTail xs) (l : Bits) :
    ∃ i h, Go table i (start l (bare xs)) (start h []) := by
  induction xs generalizing l with
  | nil => exact ⟨0,l,Go.refl _ _⟩
  | cons p xs ih =>
    obtain ⟨i,h,g⟩ := ih (fun x hx => ok x (List.mem_cons_of_mem _ hx)) (gap p l)
    exact ⟨_,h,(nextPrime (ok _ (by simp)) l (bare xs)).plus g⟩

theorem fallBack (v : validTail xs) (bad : ¬cleanTail xs)
    (hp : 2≤p) (hq : 2≤q) (l : Bits) :
    Run table (point p q l (bare xs)) (point (p-1) (q+1) l (bare xs)) := by
  by_cases both : p.Prime ∧ q.Prime
  · obtain ⟨_,back⟩ := returnTail v bad
    exact Run.ofGo (((accept both.1 both.2 l (bare xs)).plus (back _)).plus
      (reenter hp q l (bare xs)))
  obtain ⟨_,g⟩ := decline hp hq both
  exact Run.ofGo (g l _)

theorem clearRow (v : validTail xs) (bad : ¬cleanTail xs) (m : ℕ) (hq : 2≤q) (l : Bits) :
    Run table (point (m+1) q l (bare xs)) (point 1 (m+1+q-1) l (bare xs)) := by
  induction m generalizing q with
  | zero => rw [show 0+1+q-1=q by omega];exact Run.refl _
  | succ m ih =>
    rw [show m+1+1+q-1=m+1+(q+1)-1 by omega]
    exact (fallBack v bad (by omega : 2≤m+2) hq l).trans (ih (q:=q+1) (by omega))

def mixed (n : ℕ) (xs : List ℕ) := view (start [] (frame n (bare xs)))

theorem mixedHalt (hn : 4≤n) (v : validTail xs) :
    (∃ t, HaltAt table (mixed n xs) t) ↔ ¬Has n ∨ ¬cleanTail xs := by
  constructor
  · intro halt
    by_cases yes : Has n
    · right
      intro ok
      obtain ⟨t,b⟩ := (haltExists _ _).mp halt
      obtain ⟨p,q,i,_,_,g⟩ := rowYes hn yes
      obtain ⟨j,l,w⟩ := passTail ok (certificate p q [])
      have path := iterate_sound (((g [] (bare xs)).plus w).plus (drift l t))
      unfold mixed at b
      rw [show i+j+(t+4)=t+(i+j+4) by omega,run_add,b] at path
      contradiction
    exact Or.inl yes
  intro no
  have path : Run table (start [] (frame n (bare xs))) (point 1 (n-1) [] (bare xs)) := by
    rcases no with fail|bad
    · obtain ⟨_,_,g⟩ := rowNo hn fail
      exact Run.ofGo (g [] _)
    have h := clearRow v bad (n-3) (by decide : 2≤2) []
    rw [show n-3+1+2-1=n-1 by omega,show n-3+1=n-2 by omega] at h
    exact (Run.ofGo (load hn [] (bare xs))).trans h
  obtain ⟨_,g⟩ := path
  exact ⟨_,_,iterate_sound (g.plus (stop (by omega : 1≤n) [] (bare xs))),undefined n _ _⟩

theorem missingHeader (hn : 4≤n) (m : ℕ) (even : Even m) (lo : 6≤m)
    (tail : List ℕ) (v : validTail tail) :
    ∃ t, HaltAt table (mixed n ((m-2)::2::tail)) t := by
  have valid : validTail ((m-2)::2::tail) := by
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl|rfl|mem
    · omega
    · omega
    exact v _ mem
  apply (mixedHalt hn valid).mpr
  right
  intro ok
  have pr := ok (m-2) (by simp)
  obtain ⟨i,e⟩ := even
  exact (Nat.prime_def_lt'.mp pr).2 2 (by omega) (by omega) ⟨i-1,by omega⟩

end TM17.Three.Count
#print axioms TM17.Three.Count.returnTail
#print axioms TM17.Three.Count.mixedHalt
#print axioms TM17.Three.Count.missingHeader
