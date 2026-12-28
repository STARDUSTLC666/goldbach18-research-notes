import LongFront
/-!
Modified from skayla2007's submission, developed with OpenAI Codex,
in CGandGameEngineLearner/goldbach-proofs (Apache-2.0), revision
72da4dbca55f66fa6244700cfb5bf848726a9e13. See NOTICE for the earlier
skayla2007 and Google DeepMind Cryptids work. This 17-state controller
starts in A, retains the original pair encoding and provides a complete
trial at both entries. Its right-composite branch is defective.
-/
/-! Exact tapes and times for both correct branches and the erroneous
right branch. Known exterior bits are specified explicitly. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace TM17.Long
open Split (mark testTime)
variable {p q n a : ℕ}

def mergeTime (p q : ℕ) := exitTime p q+(2*(p+q)+15)
def leftTime (p : ℕ) := testTime p+(5*(mark p-1)+2*p+12)
def rightTime (p q : ℕ) := exitTime p q+(5*(mark q-1)+2*p+q+11)

/-- D0 O0 P1 P0, a C sweep, and C0 J1 O0 lead to the shared packing routine. -/
theorem reset (hp : 2≤p) (q : ℕ) (l r : Bits) :
    Go table (2*(p+q)+15) (testingZ p q l (false::false::r))
      (pairZ (p+q) 2 l r) := by
  let y := true::true::false::r
  let x := false::firstWord p l
  have start : Go table 4 (testingZ p q l (false::false::r))
      (L 2 (one q x) (false::y)) := by rfl
  have sweep := Go.sweepL (show act table 2 true=some (true,false,2) from rfl)
    q x (false::y)
  have bridge : Go table 3 (L 2 x (one q (false::y)))
      (L 15 (firstWord p l) (one (q+1) (false::y))) := by
    obtain ⟨i,rfl⟩ : ∃ i,p=i+1 := ⟨p-1,by omega⟩
    rfl
  exact (((start.plus sweep).plus bridge).plus (pack p q (by omega) l y)).time (by omega)

theorem doubleZ (hp : p.Prime) (hq : q.Prime) (l r : Bits) :
    Go table (mergeTime p q) (pairZ p q l (false::false::r)) (pairZ (p+q) 2 l r) :=
  (exitZ hp hq l _).plus (reset hp.two_le q l r)

/-- Move the marker gap right once per residual one. Each round is
D1 O1 Q0 A0 K0. Stop when D is on the very last one. -/
theorem slide (u k : ℕ) (l r : Bits) :
    Go table (5*k) (R 3 (false::one u (false::l)) (one (k+1) (false::r)))
      (R 3 (false::one (u+k) (false::l)) (true::false::r)) := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    have move : Go table 5 (R 3 (false::one u (false::l)) (one (k+2) (false::r)))
        (R 3 (false::one (u+1) (false::l)) (one (k+1) (false::r))) := by rfl
    have rest := ih (u+1)
    rw [show u+1+k=u+(k+1) by omega] at rest
    exact (move.plus rest).time (by omega)

/-- A nonzero marker always starts the same reverse P sweep. -/
theorem reverseEntry (ha : 1≤a) (lt : a+1<n) (l r : Bits) :
    Go table (5*(a-1)+6) (gate n a l r)
      (L 15 (one (n-1) (false::l)) (true::false::true::r)) := by
  obtain ⟨k,rfl⟩ : ∃ k,a=k+1 := ⟨a-1,by omega⟩
  have move := slide (n-(k+1)) k l r
  rw [show n-(k+1)+k=n-1 by omega] at move
  have bridge : Go table 6 (R 3 (false::one (n-1) (false::l)) (true::false::r))
      (L 15 (one (n-1) (false::l)) (true::false::true::r)) := by
    obtain ⟨i,e⟩ : ∃ i,n-1=i+1 := ⟨n-2,by omega⟩
    rw [e]
    rfl
  exact move.plus bridge

theorem leftReturn (ha : 1≤a) (lt : a+1<p) (l r : Bits) :
    Go table (5*(a-1)+2*p+12) (gate p a (false::false::l) r)
      (baseZ (p-1) l (true::r)) := by
  have move := reverseEntry ha lt (false::false::l) r
  exact (move.plus (pack (p-1) 0 (by omega) l (true::r))).time (by omega)

theorem leftZ (hp : 2≤p) (bad : ¬p.Prime) (l r : Bits) :
    Go table (leftTime p) (baseZ p l r) (baseZ (p-1) l (true::r)) := by
  obtain ⟨h,g⟩ := baseTest hp l r
  have pos : 1≤mark p := Nat.one_le_iff_ne_zero.mpr (fun e => bad (h.zero.mp e))
  exact g.plus (leftReturn pos h.proper l r)

/-- On a right-side rejection the extra P0 lands on the left word.
After the C sweep, the right word survives and an extra 1 follows
its delimiter. This is a concrete defect in the descent. -/
theorem rightReturn (hp : 2≤p) (ha : 1≤a) (lt : a+1<q) (l r : Bits) :
    Go table (5*(a-1)+2*p+q+11) (gate q a (firstWord p l) r)
      (pairZ (p-1) q l (true::r)) := by
  have move := reverseEntry ha lt (firstWord p l) r
  let y := false::true::r
  let x := false::false::false::l
  have back := Go.sweepL (show act table 15 true=some (true,false,15) from rfl)
    (q-1) (false::firstWord p l) (true::y)
  rw [rep_push, Nat.sub_add_cancel (by omega : 1≤q)] at back
  have cross : Go table 1 (L 15 (false::firstWord p l) (one q y))
      (L 2 (firstWord p l) (false::one q y)) := by rfl
  have sweep := Go.sweepL (show act table 2 true=some (true,false,2) from rfl)
    p x (false::one q y)
  have bridge : Go table 3 (L 2 x (one p (false::one q y)))
      (R 9 x (one p (false::one q y))) := by rfl
  have finish := assemble (by omega : 1≤p-1) l (one q y)
  rw [Nat.sub_add_cancel (by omega : 1≤p)] at finish
  exact (((((move.plus back).plus cross).plus sweep).plus bridge).plus finish).time (by omega)

theorem rightZ (hp : p.Prime) (hq : 2≤q) (bad : ¬q.Prime) (l r : Bits) :
    Go table (rightTime p q) (pairZ p q l r) (pairZ (p-1) q l (true::r)) := by
  obtain ⟨h,g⟩ := rightTest hp hq l r
  have pos : 1≤mark q := Nat.one_le_iff_ne_zero.mpr (fun e => bad (h.zero.mp e))
  exact g.plus (rightReturn hp.two_le pos h.proper l r)

theorem leftPairZ (hp : 2≤p) (bad : ¬p.Prime) (q : ℕ) (l r : Bits) :
    Go table (leftTime p) (pairZ p q l r) (pairZ (p-1) (q+1) l r) :=
  leftZ hp bad l (one q (false::r))

end TM17.Long
#print axioms TM17.Long.reset
#print axioms TM17.Long.doubleZ
#print axioms TM17.Long.slide
#print axioms TM17.Long.leftReturn
#print axioms TM17.Long.leftZ
#print axioms TM17.Long.rightReturn
#print axioms TM17.Long.rightZ
#print axioms TM17.Long.leftPairZ
