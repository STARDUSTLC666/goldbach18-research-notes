import LongGuard
/-!
Modified from skayla2007's submission, developed with OpenAI Codex,
in CGandGameEngineLearner/goldbach-proofs (Apache-2.0), revision
72da4dbca55f66fa6244700cfb5bf848726a9e13. See NOTICE for the earlier
skayla2007 and Google DeepMind Cryptids work. This 17-state controller
starts in A, retains the original pair encoding and provides a complete
trial at both entries. Its right-composite branch is defective.
-/
/-! Monitored checks and returns. The extra first word ensures that the
second trial cannot itself look like a standard input. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace TM17.Long.Watch
open Split (trial mark testTime)
variable (perm : Permit) {p q a n : ℕ}

theorem firstSafe (hp : 1≤p) (e : ℕ) (l r : Bits) :
    Safe perm (trial e 0 (firstWord p l) r) := by
  obtain ⟨i,rfl⟩ : ∃ i,p=i+1 := ⟨p-1,by omega⟩
  exact nextSafe perm e r _

theorem baseTest (hp : 2≤p) (l r : Bits)
    (safe : Safe perm (baseZ p l r)) :
    Split.Marker p (mark p) ∧
    Track perm (testTime p) (baseZ p l r) (gate p (mark p) (false::false::l) r) := by
  have z : Safe perm (trial (p-2) 0 (false::false::l) r) := by
    unfold trial
    rw [show p-2+1=p-1 by omega]
    exact safe
  have g := check perm hp (false::false::l) r z
  unfold trial at g
  rw [show p-2+1=p-1 by omega] at g
  exact g

theorem leftTest (hp : p.Prime) (l r : Bits)
    (safe : Safe perm (baseZ p l r)) :
    Track perm (testTime p) (baseZ p l r) (mid p l r) := by
  obtain ⟨h,g⟩ := baseTest perm hp.two_le l r safe
  rw [h.zero.mpr hp] at g
  exact g

theorem rightEntry (p : ℕ) (hq : 2≤q) (l r : Bits) :
    Track perm (q+3) (mid p l (one q (false::r))) (trial (q-2) 0 (firstWord p l) r) := by
  obtain ⟨e,rfl⟩ : ∃ e,q=e+2 := ⟨q-2,by omega⟩
  let x := true::true::false::firstWord p l
  have start : Track perm 4 (mid p l (one (e+2) (false::r)))
      (R 1 x (one (e+1) (false::r))) := by rfl
  have scan := Track.sweepR perm (show act table 1 true=some (false,true,1) from rfl) (by decide)
    (e+1) x (false::r)
  exact (start.plus scan).time (by omega)


theorem rightTest (hp : p.Prime) (hq : 2≤q) (l r : Bits)
    (safe : Safe perm (pairZ p q l r)) :
    Split.Marker q (mark q) ∧
    Track perm (exitTime p q) (pairZ p q l r) (gate q (mark q) (firstWord p l) r) := by
  obtain ⟨h,g⟩ := check perm hq (firstWord p l) r
    (firstSafe perm hp.pos _ l r)
  exact ⟨h,((leftTest perm hp l _ safe).plus (rightEntry perm p hq l r)).plus g⟩

theorem exitZ (hp : p.Prime) (hq : q.Prime) (l r : Bits)
    (safe : Safe perm (pairZ p q l r)) :
    Track perm (exitTime p q) (pairZ p q l r) (testingZ p q l r) := by
  obtain ⟨h,g⟩ := rightTest perm hp hq.two_le l r safe
  rw [h.zero.mpr hq] at g
  exact g

/-- J1 O1 Q1 M1 followed by n-1 visits to B1. The far tails are unchanged. -/
theorem assemble (hn : 1≤n) (l r : Bits) :
    Track perm (n+3) (R 9 (false::false::false::l) (one (n+1) (false::r)))
      (baseZ n l r) := by
  obtain ⟨e,rfl⟩ : ∃ e,n=e+1 := ⟨n-1,by omega⟩
  let x := true::true::false::false::false::l
  have start : Track perm 4 (R 9 (false::false::false::l) (one (e+1+1) (false::r)))
      (R 1 x (one e (false::r))) := by rfl
  have finish := Track.sweepR perm (show act table 1 true=some (false,true,1) from rfl) (by decide)
    e x (false::r)
  exact (start.plus finish).time (by omega)

/-- P1^n P0 C0 J0^3 joins a run of n ones to another of m+1 ones.
The same motion handles both merging and left rejection. -/
theorem pack (n m : ℕ) (hn : 1≤n) (l r : Bits) :
    Track perm (2*n+m+8) (L 15 (firstWord n l) (one (m+1) (false::r)))
      (baseZ (n+m) l r) := by
  let t := false::r
  let x := false::false::false::l
  have sweep := Track.sweepL perm (show act table 15 true=some (true,false,15) from rfl) (by decide)
    n x (one (m+1) t)
  unfold one at sweep
  rw [rep_add] at sweep
  have back : Track perm 5 (L 15 x (one (n+m+1) t))
      (R 9 x (one (n+m+1) t)) := by rfl
  exact ((sweep.plus back).plus (assemble perm (by omega : 1≤n+m) l r)).time (by omega)

theorem slide (u k : ℕ) (l r : Bits) :
    Track perm (5*k) (R 3 (false::one u (false::l)) (one (k+1) (false::r)))
      (R 3 (false::one (u+k) (false::l)) (true::false::r)) := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    have move : Track perm 5 (R 3 (false::one u (false::l)) (one (k+2) (false::r)))
        (R 3 (false::one (u+1) (false::l)) (one (k+1) (false::r))) := by rfl
    have rest := ih (u+1)
    rw [show u+1+k=u+(k+1) by omega] at rest
    exact (move.plus rest).time (by omega)

/-- A nonzero marker always starts the same reverse P sweep. -/
theorem reverseEntry (ha : 1≤a) (lt : a+1<n) (l r : Bits) :
    Track perm (5*(a-1)+6) (gate n a l r)
      (L 15 (one (n-1) (false::l)) (true::false::true::r)) := by
  obtain ⟨k,rfl⟩ : ∃ k,a=k+1 := ⟨a-1,by omega⟩
  have move := slide perm (n-(k+1)) k l r
  rw [show n-(k+1)+k=n-1 by omega] at move
  have bridge : Track perm 6 (R 3 (false::one (n-1) (false::l)) (true::false::r))
      (L 15 (one (n-1) (false::l)) (true::false::true::r)) := by
    obtain ⟨i,e⟩ : ∃ i,n-1=i+1 := ⟨n-2,by omega⟩
    rw [e]
    rfl
  exact move.plus bridge

theorem leftReturn (ha : 1≤a) (lt : a+1<p) (l r : Bits) :
    Track perm (5*(a-1)+2*p+12) (gate p a (false::false::l) r)
      (baseZ (p-1) l (true::r)) := by
  have move := reverseEntry perm ha lt (false::false::l) r
  exact (move.plus (pack perm (p-1) 0 (by omega) l (true::r))).time (by omega)

theorem leftZ (hp : 2≤p) (bad : ¬p.Prime) (l r : Bits)
    (safe : Safe perm (baseZ p l r)) :
    Track perm (leftTime p) (baseZ p l r) (baseZ (p-1) l (true::r)) := by
  obtain ⟨h,g⟩ := baseTest perm hp l r safe
  have pos : 1≤mark p := Nat.one_le_iff_ne_zero.mpr (fun e => bad (h.zero.mp e))
  exact g.plus (leftReturn perm pos h.proper l r)

/-- On a right-side rejection the extra P0 lands on the left word.
After the C sweep, the right word survives and an extra 1 follows
its delimiter. This is a concrete defect in the descent. -/
theorem rightReturn (hp : 2≤p) (ha : 1≤a) (lt : a+1<q) (l r : Bits) :
    Track perm (5*(a-1)+2*p+q+11) (gate q a (firstWord p l) r)
      (pairZ (p-1) q l (true::r)) := by
  have move := reverseEntry perm ha lt (firstWord p l) r
  let y := false::true::r
  let x := false::false::false::l
  have back := Track.sweepL perm (show act table 15 true=some (true,false,15) from rfl) (by decide)
    (q-1) (false::firstWord p l) (true::y)
  rw [rep_push, Nat.sub_add_cancel (by omega : 1≤q)] at back
  have cross : Track perm 1 (L 15 (false::firstWord p l) (one q y))
      (L 2 (firstWord p l) (false::one q y)) := by rfl
  have sweep := Track.sweepL perm (show act table 2 true=some (true,false,2) from rfl) (by decide)
    p x (false::one q y)
  have bridge : Track perm 3 (L 2 x (one p (false::one q y)))
      (R 9 x (one p (false::one q y))) := by rfl
  have finish := assemble perm (by omega : 1≤p-1) l (one q y)
  rw [Nat.sub_add_cancel (by omega : 1≤p)] at finish
  exact (((((move.plus back).plus cross).plus sweep).plus bridge).plus finish).time (by omega)

theorem rightZ (hp : p.Prime) (hq : 2≤q) (bad : ¬q.Prime) (l r : Bits)
    (safe : Safe perm (pairZ p q l r)) :
    Track perm (rightTime p q) (pairZ p q l r) (pairZ (p-1) q l (true::r)) := by
  obtain ⟨h,g⟩ := rightTest perm hp hq l r safe
  have pos : 1≤mark q := Nat.one_le_iff_ne_zero.mpr (fun e => bad (h.zero.mp e))
  exact g.plus (rightReturn perm hp.two_le pos h.proper l r)

theorem leftPairZ (hp : 2≤p) (bad : ¬p.Prime) (q : ℕ) (l r : Bits)
    (safe : Safe perm (pairZ p q l r)) :
    Track perm (leftTime p) (pairZ p q l r) (pairZ (p-1) (q+1) l r) :=
  leftZ perm hp bad l (one q (false::r)) safe

end TM17.Long.Watch
#print axioms TM17.Long.Watch.exitZ
#print axioms TM17.Long.Watch.leftPairZ
#print axioms TM17.Long.Watch.rightZ
