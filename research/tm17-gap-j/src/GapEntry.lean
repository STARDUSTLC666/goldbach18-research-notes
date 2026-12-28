import GapBase
import LongFront
/-!
Modified from skayla2007's submission, developed with OpenAI Codex,
in CGandGameEngineLearner/goldbach-proofs (Apache-2.0), revision
72da4dbca55f66fa6244700cfb5bf848726a9e13. See NOTICE for the earlier
skayla2007 and Google DeepMind Cryptids work. This 17-state local
controller uses a split right word and leaves J0 free. It is a partial
construction. No self-start or correct merge is claimed.
-/
/-!
# Absorb an arbitrary single gap in the right argument

N reads the prefix, N0 consumes its separator, B reads the suffix.
The first two cells must both be ones. The remaining length is free.
-/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace TM17.Gap
open Split (trial mark testTime)
open Long (baseZ firstWord gate)
variable (j0 : Slot) {p u k : ℕ}

def code (u k : ℕ) (r : Bits) := one u (false::one k (false::r))

def input (p u k : ℕ) (l r : Bits) := baseZ p l (code u k r)

def report (p q : ℕ) (l r : Bits) : Tape 17 :=
  R 9 (false::one (q+1) (false::firstWord (p+1) l)) (false::r)

theorem scan (a b : ℕ) (x y : Bits) :
    Go (table j0) (a+b+1) (R 13 x (code a b y))
      (R 1 (zero (a+b+1) x) (false::y)) := by
  let t := one b (false::y)
  have first := Go.sweepR (show act (table j0) 13 true=some (false,true,13) from rfl)
    a x (false::t)
  have jump : Go (table j0) 1 (R 13 (zero a x) (false::t))
      (R 1 (zero (a+1) x) t) := by rfl
  have last := Go.sweepR (show act (table j0) 1 true=some (false,true,1) from rfl)
    b (zero (a+1) x) (false::y)
  unfold zero at last
  rw [rep_add,show b+(a+1)=a+b+1 by omega] at last
  exact ((first.plus jump).plus last).time (by omega)

theorem lead (hu : 2≤u) (k : ℕ) (x y : Bits) :
    Go (table j0) (u+k+4) (R 3 (false::x) (false::code u k y))
      (trial (u+k-2) 0 (true::x) y) := by
  obtain ⟨a,rfl⟩ : ∃ a,u=a+2 := ⟨u-2,by omega⟩
  let z := true::true::false::true::x
  have init : Go (table j0) 5 (R 3 (false::x) (false::code (a+2) k y))
      (R 13 z (code a k y)) := by rfl
  unfold trial
  rw [show a+2+k-2=a+k by omega]
  exact (init.plus (scan j0 a k z y)).time (by omega)

theorem baseTest (hp : 2≤p) (l r : Bits) :
    Split.Marker p (mark p) ∧
    Go (table j0) (testTime p) (baseZ p l r) (gate p (mark p) (false::false::l) r) := by
  have g := check j0 hp (false::false::l) r
  unfold trial at g
  rw [show p-2+1=p-1 by omega] at g
  exact g

theorem rightEntry (hp : p.Prime) (hu : 2≤u) (k : ℕ) (l r : Bits) :
    Go (table j0) (testTime p+(u+k+4)) (input p u k l r)
      (trial (u+k-2) 0 (firstWord (p+1) l) r) := by
  obtain ⟨h,g⟩ := baseTest j0 hp.two_le l (code u k r)
  rw [h.zero.mpr hp] at g
  exact g.plus (lead j0 hu k (firstWord p l) r)

def bothTime (p q : ℕ) := testTime p+(q+4)+testTime q

theorem both (hp : p.Prime) (hu : 2≤u) (k : ℕ) (l r : Bits) :
    Split.Marker (u+k) (mark (u+k)) ∧
    Go (table j0) (bothTime p (u+k)) (input p u k l r)
      (gate (u+k) (mark (u+k)) (firstWord (p+1) l) r) := by
  obtain ⟨h,g⟩ := check j0 (by omega : 2≤u+k) (firstWord (p+1) l) r
  exact ⟨h,(rightEntry j0 hp hu k l r).plus g⟩

theorem success (hp : p.Prime) (hu : 2≤u) (hq : Nat.Prime (u+k)) (l r : Bits) :
    Go (table j0) (bothTime p (u+k)+3) (input p u k l (false::r))
      (report p (u+k) l r) := by
  obtain ⟨h,g⟩ := both j0 hp hu k l (false::r)
  rw [h.zero.mpr hq] at g
  exact g.plus (by rfl)

end TM17.Gap
#print axioms TM17.Gap.scan
#print axioms TM17.Gap.lead
#print axioms TM17.Gap.rightEntry
#print axioms TM17.Gap.both
#print axioms TM17.Gap.success
