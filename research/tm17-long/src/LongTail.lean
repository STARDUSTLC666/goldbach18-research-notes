import LongMoves
/-!
Modified from skayla2007's submission, developed with OpenAI Codex,
in CGandGameEngineLearner/goldbach-proofs (Apache-2.0), revision
72da4dbca55f66fa6244700cfb5bf848726a9e13. See NOTICE for the earlier
skayla2007 and Google DeepMind Cryptids work. This 17-state controller
starts in A, retains the original pair encoding and provides a complete
trial at both entries. Its right-composite branch is defective.
-/
/-!
# Every positive tail length at a double-prime exit

An extra block to the right is itself tested for primality. Length 1
halts. Prime and composite lengths follow distinct exact update rules.
-/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace TM17.Long
open Split (trial testTime mark)
variable {p q k : ℕ}

def tailStop (p q : ℕ) (l r : Bits) : Tape 17 :=
  R 4 (true::false::one q (false::firstWord p l)) (true::false::r)

theorem tailOne (p q : ℕ) (l r : Bits) :
    Go table 5 (testingZ p q l (true::false::r)) (tailStop p q l r) := by rfl

theorem tailHalt (p q : ℕ) (l r : Bits) :
    step table (view (tailStop p q l r))=none := by rfl

def tailStart (x r : Bits) : Tape 17 := R 3 (false::x) (false::r)

theorem nextWord (hk : 2≤k) (x r : Bits) :
    Go table (k+3) (tailStart x (one k (false::r))) (trial (k-2) 0 x r) := by
  obtain ⟨e,rfl⟩ : ∃ e,k=e+2 := ⟨k-2,by omega⟩
  let u := true::true::false::x
  have start : Go table 4 (tailStart x (one (e+2) (false::r)))
      (R 1 u (one (e+1) (false::r))) := by rfl
  have scan := Go.sweepR (show act table 1 true=some (false,true,1) from rfl)
    (e+1) u (false::r)
  exact (start.plus scan).time (by omega)

/-- A successful trial on the last block feeds the two final words to P. -/
theorem tailJoin (hq : 1≤q) (k : ℕ) (x y : Bits) :
    Go table (k+7) (tailStart (one k (false::one q (false::x))) (false::y))
      (L 15 (one q (false::x)) (one (k+1) (false::true::true::y))) := by
  let r := false::true::true::y
  let l := false::one q (false::x)
  have start : Go table 4 (tailStart (one k l) (false::y))
      (L 2 (one k l) r) := by rfl
  have sweep := Go.sweepL (show act table 2 true=some (true,false,2) from rfl) k l r
  have bridge : Go table 3 (L 2 l (one k r)) (L 15 (one q (false::x)) (one (k+1) r)) := by
    obtain ⟨i,rfl⟩ : ∃ i,q=i+1 := ⟨q-1,by omega⟩
    rfl
  exact ((start.plus sweep).plus bridge).time (by omega)

/-- After successful final and penultimate trials, P stops on the
separator before the penultimate word. C scans the untouched first word. -/
theorem tailSeparate (hp : 2≤p) (q k : ℕ) (l r : Bits) :
    Go table (2*p+q+6) (L 15 (one q (false::firstWord p l)) (one k (false::r)))
      (pairZ (p-1) (q+k) l r) := by
  let x := false::false::false::l
  let y := false::r
  have back := Go.sweepL (show act table 15 true=some (true,false,15) from rfl)
    q (false::firstWord p l) (one k y)
  unfold one at back
  rw [rep_add] at back
  have cross : Go table 1 (L 15 (false::firstWord p l) (one (q+k) y))
      (L 2 (firstWord p l) (false::one (q+k) y)) := by rfl
  have sweep := Go.sweepL (show act table 2 true=some (true,false,2) from rfl)
    p x (false::one (q+k) y)
  have bridge : Go table 3 (L 2 x (one p (false::one (q+k) y)))
      (R 9 x (one p (false::one (q+k) y))) := by rfl
  have finish := assemble (by omega : 1≤p-1) l (one (q+k) y)
  rw [Nat.sub_add_cancel (by omega : 1≤p)] at finish
  exact ((((back.plus cross).plus sweep).plus bridge).plus finish).time (by omega)

def tailPrimeTime (p q k : ℕ) := testTime k+2*k+q+2*p+16
def tailCompositeTime (p q k : ℕ) := testTime k+5*(mark k-1)+2*(k+p+q)+20

theorem tailPrime (hp : 2≤p) (hq : 1≤q) (hk : k.Prime) (l r : Bits) :
    Go table (tailPrimeTime p q k)
      (testingZ p q l (one k (false::false::r)))
      (pairZ (p-1) (q+k+1) l (true::true::r)) := by
  let x := one q (false::firstWord p l)
  let y := false::r
  have start := nextWord hk.two_le x y
  have test := primeTest hk x y
  have join := tailJoin hq k (firstWord p l) r
  have done := tailSeparate hp q (k+1) l (true::true::r)
  rw [show q+(k+1)=q+k+1 by omega] at done
  exact (((start.plus test).plus join).plus done).time (by unfold tailPrimeTime; omega)

/-- A rejected final word starts the ordinary P sweep one block further right. -/
theorem tailCombine (hp : 1≤p) (q k : ℕ) (l r : Bits) :
    Go table (2*(p+q)+k+12)
      (L 15 (one k (false::one q (false::firstWord p l))) (true::false::r))
      (pairZ (p+q) (k+1) l r) := by
  let y := one (k+1) (false::r)
  let x := false::firstWord p l
  have back := Go.sweepL (show act table 15 true=some (true,false,15) from rfl)
    k (false::one q x) (true::false::r)
  rw [rep_push] at back
  have cross : Go table 1 (L 15 (false::one q x) y)
      (L 2 (one q x) (false::y)) := by rfl
  have sweep := Go.sweepL (show act table 2 true=some (true,false,2) from rfl)
    q x (false::y)
  have bridge : Go table 3 (L 2 x (one q (false::y)))
      (L 15 (firstWord p l) (one (q+1) (false::y))) := by
    obtain ⟨i,rfl⟩ : ∃ i,p=i+1 := ⟨p-1,by omega⟩
    rfl
  have finish := pack p q hp l y
  exact ((((back.plus cross).plus sweep).plus bridge).plus finish).time (by omega)

theorem tailComposite (hp : 1≤p) (q : ℕ) (hk : 2≤k) (bad : ¬k.Prime) (l r : Bits) :
    Go table (tailCompositeTime p q k) (testingZ p q l (one k (false::r)))
      (pairZ (p+q) k l (true::r)) := by
  let x := one q (false::firstWord p l)
  have start := nextWord hk x r
  obtain ⟨h,test⟩ := check hk x r
  have pos : 1≤mark k := Nat.one_le_iff_ne_zero.mpr (fun e => bad (h.zero.mp e))
  have move := reverseEntry pos h.proper x r
  have done := tailCombine hp q (k-1) l (true::r)
  rw [Nat.sub_add_cancel (by omega : 1≤k)] at done
  exact (((start.plus test).plus move).plus done).time (by unfold tailCompositeTime; omega)

end TM17.Long
#print axioms TM17.Long.tailOne
#print axioms TM17.Long.tailHalt
#print axioms TM17.Long.nextWord
#print axioms TM17.Long.tailJoin
#print axioms TM17.Long.tailSeparate
#print axioms TM17.Long.tailPrime
#print axioms TM17.Long.tailCombine
#print axioms TM17.Long.tailComposite

namespace TM17.Long

/-- The three corrupted checkpoints in the blank run.
No transition-by-transition simulation is needed. -/
theorem from79 :
    Go table 203 (testingZ 79 17 [] (one 2 (zero 14 [])))
      (pairZ 78 20 [] (one 2 (zero 12 []))) :=
  (tailPrime (by decide : 2≤79) (by decide : 1≤17) (by decide : Nat.Prime 2)
    [] (zero 12 [])).time (by decide)

theorem from67 :
    Go table 251 (testingZ 67 29 [] (one 4 (zero 12 [])))
      (pairZ 96 4 [] (one 1 (zero 11 []))) :=
  (tailComposite (by decide : 1≤67) 29 (by decide : 2≤4) (by decide)
    [] (zero 11 [])).time (by decide)

theorem from89 :
    Go table 5 (testingZ 89 11 [] (one 1 (zero 11 [])))
      (R 4 (true::false::one 11 (false::one 89 (zero 3 []))) (true::zero 11 [])) :=
  tailOne 89 11 [] (zero 10 [])

end TM17.Long
#print axioms TM17.Long.from79
#print axioms TM17.Long.from67
#print axioms TM17.Long.from89
