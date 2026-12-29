import ShiftPair
import RepeatSpan
/-! All searches are organized around odd left candidates.
A failed right test skips exactly the next even candidate.
A failed odd left test has an even composite successor, so it is
paired with that following test. The input p=2 is never used. -/
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 7000
namespace TM17.Shift
variable {n p q : ℕ}

def Gold (n : ℕ) := ∃ a b, a+b=n ∧ a.Prime ∧ b.Prime
def goldbach := ∀ n, 4≤n → 2∣n → Gold n
def bad (n : ℕ) := 4≤n ∧ 2∣n ∧ ¬Gold n
def Hit (n i : ℕ) := i.Prime ∧ (n-i).Prime
def Best (n p i : ℕ) :=
  1≤i ∧ i%2=1 ∧ i≤p ∧ (i=1 ∨ Hit n i) ∧
  (∀ j, i<j → j≤p → j%2=1 → ¬Hit n j)
def here (n p : ℕ) (l r : Bits) := point p (n-p) l r
def base (n : ℕ) (l r : Bits) := point (n-3) 3 l r

theorem oddPair {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (h : a+b=n)
    (hn : 6≤n) (even : 2∣n) : a%2=1 ∧ b%2=1 ∧ 3≤a ∧ 3≤b := by
  have := ha.eq_two_or_odd
  have := hb.eq_two_or_odd
  have := ha.two_le
  have := hb.two_le
  omega

theorem dropOdd (hp : 3≤p) (odd : p%2=1) (hq : 3≤q)
    (fail : ¬(p.Prime ∧ q.Prime)) (l r : Bits) :
    Run1 table (point p q l r) (point (p-2) (q+2) l r) := by
  by_cases pr : p.Prime
  · have g := failRight pr hp (by omega : 2≤q) (fun h => fail ⟨pr,h⟩) l r
    exact Run1.ofGo (by unfold rightTime;omega) g
  have big : 5≤p := by
    by_contra! small
    exact pr (by rw [show p=3 by omega];decide)
  have even : ¬(p-1).Prime := fun h =>
    (Nat.prime_def_lt'.mp h).2 2 (by omega) (by omega) (by omega)
  have g := (failLeft (by omega : 2≤p) pr q l r).plus
    (failLeft (by omega : 2≤p-1) even (q+1) l r)
  exact Run1.ofGo (by unfold leftTime;omega) g

theorem scan (hp : 1≤p) (odd : p%2=1) (bound : p+3≤n) (l r : Bits) :
    ∃ i, Best n p i ∧ Run table (here n p l r) (here n i l r) := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    by_cases take : p=1 ∨ Hit n p
    · exact ⟨p,⟨hp,odd,le_rfl,take,by intros;omega⟩,Run.refl _⟩
    have big : 3≤p := by
      by_contra! small
      exact take (.inl (by omega))
    have miss : ¬Hit n p := fun h => take (.inr h)
    obtain ⟨i,⟨lo,o,hi,good,no⟩,path⟩ :=
      ih (p-2) (by omega) (by omega) (by omega) (by omega)
    have g := dropOdd big odd (by omega : 3≤n-p) miss l r
    rw [show n-p+2=n-(p-2) by omega] at g
    refine ⟨i,⟨lo,o,by omega,good,?_⟩,g.run.trans path⟩
    intro j low high oj
    by_cases same : j=p
    · rw [same];exact miss
    exact no j low (by omega) oj

theorem search (hn : 6≤n) (even : 2∣n) (l r : Bits) :
    ∃ i, Best n (n-3) i ∧ (Gold n ↔ 1<i) ∧
      Run table (base n l r) (here n i l r) := by
  obtain ⟨i,h,g⟩ := scan (p:=n-3) (n:=n) (by omega) (by omega) (by omega) l r
  unfold here at g
  rw [show n-(n-3)=3 by omega] at g
  refine ⟨i,h,?_,g⟩
  obtain ⟨lo,_,hi,good,no⟩ := h
  constructor
  · rintro ⟨a,b,e,ha,hb⟩
    obtain ⟨oa,_,ba,bb⟩ := oddPair ha hb e hn even
    by_contra! small
    exact no a (by omega) (by omega) oa ⟨ha,by rwa [show n-a=b by omega]⟩
  intro ok
  have win := good.resolve_left (by omega)
  exact ⟨i,n-i,by omega,win⟩

theorem advance (hn : 6≤n) (even : 2∣n) (g : Gold n) (l r : Bits) :
    Run1 table (base n l (more r)) (base (n+2) l r) := by
  obtain ⟨i,h,eq,t⟩ := search hn even l (more r)
  have good := eq.mp g
  have win := h.2.2.2.1.resolve_left (by omega)
  have hi := h.2.2.1
  have e : i+(n-i)=n := by omega
  have s := rise win.1 win.2 (by rw [e];exact even) l r
  rw [e,show n-1=n+2-3 by omega] at s
  exact t.trans_run1 s

theorem failed (hn : 6≤n) (even : 2∣n) (miss : ¬Gold n) (l r : Bits) :
    Repeat.cycleFrom table (view (base n l r)) := by
  obtain ⟨i,h,eq,g⟩ := search hn even l r
  have lo := h.1
  have no := mt eq.mpr miss
  rw [show i=1 by omega] at g
  have cycle : Go table 2 (here n 1 l r) (here n 1 l r) := loopOne _ _
  exact ⟨_,(g.trans_run1 (Run1.ofGo (by decide) cycle)).reaches,
    (Run1.ofGo (by decide) cycle).reaches⟩

end TM17.Shift
#print axioms TM17.Shift.dropOdd
#print axioms TM17.Shift.search
#print axioms TM17.Shift.advance
#print axioms TM17.Shift.failed
