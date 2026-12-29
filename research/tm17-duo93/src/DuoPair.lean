import DuoCore
/-! Uniform failure, including failure on the right. Four steps after
success reinterpret both fields as a bounded trial on the next even sum. -/
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 5500
namespace TM17.Duo
open Split (mark testTime trialCost)
variable {n p q : ℕ}

def bothTime (p q : ℕ) := testTime p + (q+2) + testTime q
def leftTime (p : ℕ) := testTime p + rewindTime p (mark p) + (p+5)
def rightTime (p q : ℕ) := bothTime p q + rewindTime q (mark q) + (p+2) + (p+5)
def badTime (p q : ℕ) := if p.Prime then rightTime p q else leftTime p

theorem failLeft (hp : 2≤p) (bad : ¬p.Prime) (q : ℕ) (l r : Bits) :
    Go table (leftTime p) (point p q l r) (point (p-1) (q+1) l r) := by
  obtain ⟨ha,bd⟩ := positive hp bad
  have t := (test hp (true::l) (field q r)).2
  exact (t.plus (rewind ha bd _ _)).plus (launch hp l (field q r))

theorem toRight (hp : p.Prime) (hq : 1≤q) (l r : Bits) :
    Go table (testTime p+(q+2)) (point p q l r) (entry q (stack p l) r) :=
  (prime hp _ _).plus (rightLaunch p hq l r)

theorem failRight (hp : p.Prime) (hq : 2≤q) (bad : ¬q.Prime) (l r : Bits) :
    Go table (rightTime p q) (point p q l r) (point (p-1) (q+1) l r) := by
  obtain ⟨ha,bd⟩ := positive hq bad
  have t := (toRight hp (by omega : 1≤q) l r).plus (test hq _ _).2
  have s := (t.plus (rewind ha bd _ _)).plus (cross p _ _)
  exact s.plus (launch hp.two_le _ _)

theorem reject (hp : 2≤p) (hq : 2≤q) (bad : ¬(p.Prime ∧ q.Prime)) (l r : Bits) :
    Go table (badTime p q) (point p q l r) (point (p-1) (q+1) l r) := by
  unfold badTime
  by_cases h : p.Prime
  · rw [ite_eq_left h]
    exact failRight h hq (fun hq => bad ⟨h,hq⟩) l r
  rw [ite_eq_right h]
  exact failLeft hp h q l r

def more (r : Bits) := false::false::r
def signal (p q : ℕ) (l r : Bits) := gate q 0 (stack p l) r
def joined (p q : ℕ) (l r : Bits) := trial q p (true::l) (true::false::r)
theorem both (hp : p.Prime) (hq : q.Prime) (l r : Bits) :
    Go table (bothTime p q) (point p q l r) (signal p q l r) :=
  (toRight hp (Nat.le_trans (by decide) hq.two_le) l r).plus (prime hq _ _)

theorem join (p q : ℕ) (l r : Bits) :
    Go table 4 (signal p q l (more r)) (joined p q l r) := rfl

def riseTime (p q x : ℕ) :=
  bothTime p q + 4 + trialCost q p + rewindTime (p+q+2) x + (p+q+2+5)

def Factor (n q x : ℕ) := x+1 ∣ n ∧ x≤q ∧ (∀ d, x+1<d → d≤q+1 → ¬d ∣ n)
theorem bounded (p q : ℕ) (l r : Bits) :
    ∃ x, Factor (p+q+2) q x ∧
      Go table (trialCost q p) (joined p q l r)
        (gate (p+q+2) x (true::l) (true::false::r)) :=
  QueueColor.bounded rules q p (p+q+2) (by omega) (true::l) (true::false::r)

theorem riseAt {x : ℕ} (hp : p.Prime) (hq : q.Prime) (pos : 0<x)
    (hx : Factor (p+q+2) q x) (l r : Bits) :
    Go table (riseTime p q x) (point p q l (more r)) (point (p+q+1) 1 l r) := by
  obtain ⟨y,hy,g⟩ := bounded p q l r
  have same : x=y := by
    rcases lt_trichotomy x y with lt|eq|gt
    · exact (hx.2.2 (y+1) (by omega) (Nat.succ_le_succ hy.2.1) hy.1).elim
    · exact eq
    exact (hy.2.2 (x+1) (by omega) (Nat.succ_le_succ hx.2.1) hx.1).elim
  subst y
  have path := ((both hp hq l (more r)).plus (join p q l r)).plus g
  have b := hx.2.1
  have h := path.plus (rewind pos (by omega : x≤p+q+2) _ _)
  exact h.plus (launch (by omega : 2≤p+q+2) _ _)

theorem rise (hp : p.Prime) (hq : q.Prime) (even : 2∣p+q) (l r : Bits) :
    Run1 table (point p q l (more r)) (point (p+q+1) 1 l r) := by
  obtain ⟨x,h,_⟩ := bounded p q l r
  have sq := hq.two_le
  have pos : 0<x := by
    by_contra! z
    exact h.2.2 2 (by omega) (by omega) (by omega)
  exact Run1.ofGo (by unfold riseTime;omega) (riseAt hp hq pos h l r)

end TM17.Duo
#print axioms TM17.Duo.reject
#print axioms TM17.Duo.both
#print axioms TM17.Duo.riseAt
#print axioms TM17.Duo.rise
