import LongGuardMoves
/-!
Modified from skayla2007's submission, developed with OpenAI Codex,
in CGandGameEngineLearner/goldbach-proofs (Apache-2.0), revision
72da4dbca55f66fa6244700cfb5bf848726a9e13. See NOTICE for the earlier
skayla2007 and Google DeepMind Cryptids work. This 17-state controller
starts in A, retains the original pair encoding and provides a complete
trial at both entries. Its right-composite branch is defective.
-/
/-! Monitoring the third division on a positive tail. The preceding
second word provides a visible extra one at B0. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace TM17.Long.Watch
open Split (trial testTime mark)
variable (perm : Permit) {p q k : ℕ}

theorem tailSafe (hq : 1≤q) (e : ℕ) (x r : Bits) :
    Safe perm (trial e 0 (one q x) r) := by
  obtain ⟨i,rfl⟩ : ∃ i,q=i+1 := ⟨q-1,by omega⟩
  exact nextSafe perm e r _

theorem tailOne (p : ℕ) (hq : 1≤q) (l r : Bits) :
    Track perm 5 (testingZ p q l (true::false::r)) (tailStop p q l r) := by
  let x := true::true::false::one q (false::firstWord p l)
  have path : Track perm 4 (testingZ p q l (true::false::r)) (R 1 x (false::r)) := rfl
  have safe : Safe perm (R 1 x (false::r)) := by
    apply splitLeft perm _ _ 0 3 (by decide)
    · rfl
    · obtain ⟨i,rfl⟩ : ∃ i,q=i+1 := ⟨q-1,by omega⟩
      rfl
  exact path.plus (Track.one safe (by rfl))

theorem nextWord (hk : 2≤k) (x r : Bits) :
    Track perm (k+3) (tailStart x (one k (false::r))) (trial (k-2) 0 x r) := by
  obtain ⟨e,rfl⟩ : ∃ e,k=e+2 := ⟨k-2,by omega⟩
  let u := true::true::false::x
  have start : Track perm 4 (tailStart x (one (e+2) (false::r)))
      (R 1 u (one (e+1) (false::r))) := by rfl
  have scan := Track.sweepR perm (show act table 1 true=some (false,true,1) from rfl) (by decide)
    (e+1) u (false::r)
  exact (start.plus scan).time (by omega)

/-- A successful trial on the last block feeds the two final words to P. -/
theorem tailJoin (hq : 1≤q) (k : ℕ) (x y : Bits) :
    Track perm (k+7) (tailStart (one k (false::one q (false::x))) (false::y))
      (L 15 (one q (false::x)) (one (k+1) (false::true::true::y))) := by
  let r := false::true::true::y
  let l := false::one q (false::x)
  have start : Track perm 4 (tailStart (one k l) (false::y))
      (L 2 (one k l) r) := by rfl
  have sweep := Track.sweepL perm (show act table 2 true=some (true,false,2) from rfl) (by decide) k l r
  have bridge : Track perm 3 (L 2 l (one k r)) (L 15 (one q (false::x)) (one (k+1) r)) := by
    obtain ⟨i,rfl⟩ : ∃ i,q=i+1 := ⟨q-1,by omega⟩
    rfl
  exact ((start.plus sweep).plus bridge).time (by omega)

/-- After successful final and penultimate trials, P stops on the
separator before the penultimate word. C scans the untouched first word. -/
theorem tailSeparate (hp : 2≤p) (q k : ℕ) (l r : Bits) :
    Track perm (2*p+q+6) (L 15 (one q (false::firstWord p l)) (one k (false::r)))
      (pairZ (p-1) (q+k) l r) := by
  let x := false::false::false::l
  let y := false::r
  have back := Track.sweepL perm (show act table 15 true=some (true,false,15) from rfl) (by decide)
    q (false::firstWord p l) (one k y)
  unfold one at back
  rw [rep_add] at back
  have cross : Track perm 1 (L 15 (false::firstWord p l) (one (q+k) y))
      (L 2 (firstWord p l) (false::one (q+k) y)) := by rfl
  have sweep := Track.sweepL perm (show act table 2 true=some (true,false,2) from rfl) (by decide)
    p x (false::one (q+k) y)
  have bridge : Track perm 3 (L 2 x (one p (false::one (q+k) y)))
      (R 9 x (one p (false::one (q+k) y))) := by rfl
  have finish := assemble perm (by omega : 1≤p-1) l (one (q+k) y)
  rw [Nat.sub_add_cancel (by omega : 1≤p)] at finish
  exact ((((back.plus cross).plus sweep).plus bridge).plus finish).time (by omega)


theorem tailPrime (hp : 2≤p) (hq : 1≤q) (hk : k.Prime) (l r : Bits) :
    Track perm (tailPrimeTime p q k)
      (testingZ p q l (one k (false::false::r)))
      (pairZ (p-1) (q+k+1) l (true::true::r)) := by
  let x := one q (false::firstWord p l)
  let y := false::r
  have start := nextWord perm hk.two_le x y
  have test := primeTest perm hk x y (tailSafe perm hq _ _ y)
  have join := tailJoin perm hq k (firstWord p l) r
  have done := tailSeparate perm hp q (k+1) l (true::true::r)
  rw [show q+(k+1)=q+k+1 by omega] at done
  exact (((start.plus test).plus join).plus done).time (by unfold tailPrimeTime; omega)

/-- A rejected final word starts the ordinary P sweep one block further right. -/
theorem tailCombine (hp : 1≤p) (q k : ℕ) (l r : Bits) :
    Track perm (2*(p+q)+k+12)
      (L 15 (one k (false::one q (false::firstWord p l))) (true::false::r))
      (pairZ (p+q) (k+1) l r) := by
  let y := one (k+1) (false::r)
  let x := false::firstWord p l
  have back := Track.sweepL perm (show act table 15 true=some (true,false,15) from rfl) (by decide)
    k (false::one q x) (true::false::r)
  rw [rep_push] at back
  have cross : Track perm 1 (L 15 (false::one q x) y)
      (L 2 (one q x) (false::y)) := by rfl
  have sweep := Track.sweepL perm (show act table 2 true=some (true,false,2) from rfl) (by decide)
    q x (false::y)
  have bridge : Track perm 3 (L 2 x (one q (false::y)))
      (L 15 (firstWord p l) (one (q+1) (false::y))) := by
    obtain ⟨i,rfl⟩ : ∃ i,p=i+1 := ⟨p-1,by omega⟩
    rfl
  have finish := pack perm p q hp l y
  exact ((((back.plus cross).plus sweep).plus bridge).plus finish).time (by omega)

theorem tailComposite (hp : 1≤p) (hq : 1≤q) (hk : 2≤k) (bad : ¬k.Prime) (l r : Bits) :
    Track perm (tailCompositeTime p q k) (testingZ p q l (one k (false::r)))
      (pairZ (p+q) k l (true::r)) := by
  let x := one q (false::firstWord p l)
  have start := nextWord perm hk x r
  obtain ⟨h,test⟩ := check perm hk x r (tailSafe perm hq _ _ r)
  have pos : 1≤mark k := Nat.one_le_iff_ne_zero.mpr (fun e => bad (h.zero.mp e))
  have move := reverseEntry perm pos h.proper x r
  have done := tailCombine perm hp q (k-1) l (true::r)
  rw [Nat.sub_add_cancel (by omega : 1≤k)] at done
  exact (((start.plus test).plus move).plus done).time (by unfold tailCompositeTime; omega)

end TM17.Long.Watch
#print axioms TM17.Long.Watch.tailOne
#print axioms TM17.Long.Watch.tailPrime
#print axioms TM17.Long.Watch.tailComposite
