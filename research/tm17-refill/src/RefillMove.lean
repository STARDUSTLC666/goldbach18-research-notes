import RefillCore
/-! Left-composite descent and right testing in Refill17. See NOTICE. -/
set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace TM17.Refill
open Split (testTime mark trial)
variable (o0 : Slot) {n a p q u k : ℕ}

def code (u k : ℕ) (r : Bits) := one u (false::one k (false::r))
def pre (p : ℕ) (l : Bits) := one (p+1) (false::false::l)
def entry (p u k : ℕ) (l r : Bits) : Tape 17 :=
  trial (p-2) 0 (false::l) (code u k r)

theorem scan (i j : ℕ) (x y : Bits) :
    Go (table o0) (i+j+1) (R 13 x (code i j y))
      (R 1 (zero (i+j+1) x) (false::y)) := by
  let t := one j (false::y)
  have first := Go.sweepR (show act (table o0) 13 true=some (false,true,13) from rfl)
    i x (false::t)
  have jump : Go (table o0) 1 (R 13 (zero i x) (false::t))
      (R 1 (zero (i+1) x) t) := by rfl
  have last := Go.sweepR (show act (table o0) 1 true=some (false,true,1) from rfl)
    j (zero (i+1) x) (false::y)
  unfold zero at last
  rw [rep_add,show j+(i+1)=i+j+1 by omega] at last
  exact ((first.plus jump).plus last).time (by omega)

theorem rightTrial (hp : p.Prime) (hu : 2≤u) (k : ℕ) (l r : Bits) :
    Go (table o0) (testTime p+(u+k+2)) (entry p u k l r)
      (trial (u+k-2) 0 (pre p l) r) := by
  obtain ⟨i,rfl⟩ : ∃ i,u=i+2 := ⟨u-2,by omega⟩
  have g := primeTest o0 hp (false::l) (code (i+2) k r)
  let x := true::true::false::pre p l
  have h : Go (table o0) 3 (R 3 (pre p l) (false::code (i+2) k r))
      (R 13 x (code i k r)) := by rfl
  have path := (g.plus h).plus (scan o0 i k x r)
  rw [show i+2+k-2=i+k by omega]
  exact path.time (by omega)

def bothTime (p q : ℕ) := testTime p + (q+2) + testTime q

theorem both (hp : p.Prime) (hu : 2≤u) (k : ℕ) (l r : Bits) :
    Split.Marker (u+k) (mark (u+k)) ∧
    Go (table o0) (bothTime p (u+k)) (entry p u k l r)
      (gate (u+k) (mark (u+k)) (pre p l) r) := by
  obtain ⟨z,g⟩ := check o0 (by omega : 2≤u+k) (pre p l) r
  exact ⟨z,(rightTrial o0 hp hu k l r).plus g⟩

theorem restore (hn : 4≤n) (l r : Bits) :
    Go (table o0) (n+4) (L 2 (false::false::l) (one n (false::r)))
      (trial (n-2-2) 0 (false::l) (true::r)) := by
  obtain ⟨i,rfl⟩ : ∃ i,n=i+4 := ⟨n-4,by omega⟩
  let x := true::true::false::false::l
  have start : Go (table o0) 5 (L 2 (false::false::l) (one (i+4) (false::r)))
      (R 15 x (one (i+2) (false::r))) := by rfl
  have mid := Go.sweepR (show act (table o0) 15 true=some (false,true,15) from rfl)
    (i+2) x (false::r)
  have last : Go (table o0) 1 (R 15 (zero (i+2) x) (false::r))
      (trial (i+4-2-2) 0 (false::l) (true::r)) := by
    rw [show i+4-2-2=i by omega];rfl
  exact ((start.plus mid).plus last).time (by omega)

theorem back (pos : 1≤a) (lt : a+1≤n) (x r : Bits) :
    Go (table o0) (n+2-a) (gate n a x r)
      (L 2 (false::x) (one (n+1) (false::r))) := by
  obtain ⟨b,rfl⟩ : ∃ b,a=b+1 := ⟨a-1,by omega⟩
  have h : Go (table o0) 1 (gate n (b+1) x r)
      (L 2 (one (n+1-(b+1)) (false::x)) (one (b+1) (false::r))) := by rfl
  have g := Go.sweepL (show act (table o0) 2 true=some (true,false,2) from rfl)
    (n+1-(b+1)) (false::x) (one (b+1) (false::r))
  unfold one at g
  rw [rep_add,show n+1-(b+1)+(b+1)=n+1 by omega] at g
  exact (h.plus g).time (by omega)

def leftTime (p : ℕ) := testTime p + (p+2-mark p) + (p+1+4)
theorem left (hp : 2≤p) (bad : ¬p.Prime) (u k : ℕ) (l r : Bits) :
    Go (table o0) (leftTime p) (entry p u k l r) (entry (p-1) (u+1) k l r) := by
  obtain ⟨h,g⟩ := check o0 hp (false::l) (code u k r)
  have pos : 1≤mark p := Nat.one_le_iff_ne_zero.mpr (fun e => bad (h.zero.mp e))
  have lt := h.proper
  have full := (g.plus (back o0 pos lt.le _ _)).plus (restore o0 (by omega : 4≤p+1) _ _)
  rw [show p+1-2=p-1 by omega] at full
  exact full


end TM17.Refill
#print axioms TM17.Refill.both
#print axioms TM17.Refill.left
