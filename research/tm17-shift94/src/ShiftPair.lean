import ShiftCore
/-! On the right, the marker occupies the last cell of the old field.
A right failure therefore shifts twice. A success enters a bounded
division of the even sum itself, leaving two trailing ones. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6300
namespace TM17.Shift
open Split (mark testTime trialCost)
variable {p q : ℕ}

def bothTime (p q : ℕ) := testTime p + (q+3) + testTime q
def leftTime (p : ℕ) := testTime p + rewindTime p (mark p) + (p+5)
def rightTime (p q : ℕ) := bothTime p q + rewindTime q (mark q) + (p-1+2) + (p-1+5)

theorem failLeft (hp : 2≤p) (bad : ¬p.Prime) (q : ℕ) (l r : Bits) :
    Go table (leftTime p) (point p q l r) (point (p-1) (q+1) l r) := by
  obtain ⟨ha,bd⟩ := positive hp bad
  have t := (test hp (true::l) (one q (false::r))).2
  exact (t.plus (rewind ha bd _ _)).plus (launch hp l _)

theorem toRight (hp : p.Prime) (hq : 1≤q) (l r : Bits) :
    Go table (testTime p+(q+3)) (point p q l r) (entry q (stack (p-1) l) r) :=
  (prime hp _ _).plus (rightLaunch (Nat.le_trans (by decide) hp.two_le) hq l r)

theorem failRight (hp : p.Prime) (big : 3≤p) (hq : 2≤q) (bad : ¬q.Prime) (l r : Bits) :
    Go table (rightTime p q) (point p q l r) (point (p-2) (q+2) l r) := by
  obtain ⟨ha,bd⟩ := positive hq bad
  have t := (toRight hp (by omega : 1≤q) l r).plus (test hq _ _).2
  have s := (t.plus (rewind ha bd _ _)).plus (cross (p-1) _ _)
  exact s.plus (launch (by omega : 2≤p-1) _ _)

def more (r : Bits) := false::false::r
def signal (p q : ℕ) (l r : Bits) := gate q 0 (stack (p-1) l) r
def joined (p q : ℕ) (l r : Bits) := trial (q-1) (p-1) (true::l) (true::true::false::r)
theorem both (hp : p.Prime) (hq : q.Prime) (l r : Bits) :
    Go table (bothTime p q) (point p q l r) (signal p q l r) :=
  (toRight hp (Nat.le_trans (by decide) hq.two_le) l r).plus (prime hq _ _)

theorem join (p : ℕ) (hq : 1≤q) (l r : Bits) :
    Go table 7 (signal p q l (more r)) (joined p q l r) := by
  obtain ⟨i,rfl⟩ : ∃ i,q=i+1 := ⟨q-1,by omega⟩
  rfl

def riseTime (p q x : ℕ) :=
  bothTime p q + 7 + trialCost (q-1) (p-1) + rewindTime (p+q) x + (p+q+5)

def Factor (n q x : ℕ) := x+1 ∣ n ∧ x+1≤q ∧ (∀ d, x+1<d → d≤q → ¬d ∣ n)
theorem bounded (hp : 1≤p) (hq : 1≤q) (l r : Bits) :
    ∃ x, Factor (p+q) q x ∧
      Go table (trialCost (q-1) (p-1)) (joined p q l r)
        (gate (p+q) x (true::l) (true::true::false::r)) := by
  obtain ⟨x,⟨dv,b,m⟩,g⟩ := QueueColor.bounded rules (q-1) (p-1)
    (p+q) (by omega) (true::l) (true::true::false::r)
  exact ⟨x,⟨dv,by omega,fun d lo hi => m _ lo (by omega)⟩,g⟩

theorem riseAt {x : ℕ} (hp : p.Prime) (hq : q.Prime) (pos : 0<x)
    (hx : Factor (p+q) q x) (l r : Bits) :
    Go table (riseTime p q x) (point p q l (more r)) (point (p+q-1) 3 l r) := by
  have sp := hp.two_le
  have sq := hq.two_le
  obtain ⟨y,hy,g⟩ := bounded (by omega : 1≤p) (by omega : 1≤q) l r
  have same : x=y := by
    rcases lt_trichotomy x y with lt|eq|gt
    · exact (hx.2.2 (y+1) (by omega) hy.2.1 hy.1).elim
    · exact eq
    exact (hy.2.2 (x+1) (by omega) hx.2.1 hx.1).elim
  subst y
  have path := ((both hp hq l (more r)).plus (join p (by omega) l r)).plus g
  have b := hx.2.1
  have h := path.plus (rewind pos (by omega : x≤p+q) _ _)
  exact h.plus (launch (by omega : 2≤p+q) _ _)

theorem rise (hp : p.Prime) (hq : q.Prime) (even : 2∣p+q) (l r : Bits) :
    Run1 table (point p q l (more r)) (point (p+q-1) 3 l r) := by
  have sp := hp.two_le
  have sq := hq.two_le
  obtain ⟨x,h,_⟩ := bounded (by omega : 1≤p) (by omega : 1≤q) l r
  have pos : 0<x := by
    by_contra! z
    exact h.2.2 2 (by omega) sq even
  exact Run1.ofGo (by unfold riseTime;omega) (riseAt hp hq pos h l r)

end TM17.Shift
#print axioms TM17.Shift.failLeft
#print axioms TM17.Shift.failRight
#print axioms TM17.Shift.both
#print axioms TM17.Shift.riseAt
#print axioms TM17.Shift.rise
