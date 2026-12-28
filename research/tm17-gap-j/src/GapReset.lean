import GapDown
import LongTape
/-!
Modified from skayla2007's submission, developed with OpenAI Codex,
in CGandGameEngineLearner/goldbach-proofs (Apache-2.0), revision
72da4dbca55f66fa6244700cfb5bf848726a9e13. See NOTICE for the earlier
skayla2007 and Google DeepMind Cryptids work. This 17-state local
controller uses a split right word and leaves J0 free. It is a partial
construction. No self-start or correct merge is claimed.
-/
/-!
# A specific J0 yields exact resets through a right argument of one

If the new left number is prime, the next input still has a one on the
right. The following module bounds the number of these extra jumps.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace TM17.Gap
open Split (testTime)
open Long (baseZ pairZ firstWord gate pair viewPair)
variable {p u k q : ℕ}

def resetSlot : Slot := some (false,false,14)
abbrev program := table resetSlot

theorem pack (hp : 1≤p) (q : ℕ) (l r : Bits) :
    Go program (2*(p+q)+8) (report p q l r) (pairZ (p+q+1) 1 l r) := by
  let x := false::firstWord (p+1) l
  let y := true::false::r
  have start : Go program 3 (report p q l r) (L 15 (one q x) (false::y)) := by rfl
  have back := Go.sweepL (show act program 15 true=some (true,false,15) from rfl)
    q x (false::y)
  have cross : Go program 1 (L 15 x (one q (false::y)))
      (L 2 (firstWord (p+1) l) (false::one q (false::y))) := by rfl
  have home := Go.sweepL (show act program 2 true=some (true,false,2) from rfl)
    (p+1) (zero 3 l) (false::one q (false::y))
  let left := true::true::zero 3 l
  have restart : Go program 3 (L 2 (zero 3 l) (one (p+1) (false::one q (false::y))))
      (R 13 left (code (p-1) q y)) := by
    obtain ⟨i,rfl⟩ : ∃ i,p=i+1 := ⟨p-1,by omega⟩
    rfl
  have finish := scan resetSlot (p-1) q left y
  rw [show p-1+q+1=p+q by omega] at finish
  exact (((((start.plus back).plus cross).plus home).plus restart).plus finish).time (by omega)

def joinTime (p q : ℕ) := bothTime p q + 3 + (2*(p+q)+8)

theorem joinZ (hp : p.Prime) (hu : 2≤u) (hq : Nat.Prime (u+k)) (l r : Bits) :
    Go program (joinTime p (u+k)) (input p u k l (false::r))
      (pairZ (p+(u+k)+1) 1 l r) :=
  (success resetSlot hp hu hq l r).plus (pack hp.pos (u+k) l r)

def bumpTime (p : ℕ) := testTime p + 8 + (2*(p+1)+8)

theorem bumpZ (hp : p.Prime) (l r : Bits) :
    Go program (bumpTime p) (pairZ p 1 l (false::false::r)) (pairZ (p+2) 1 l r) := by
  obtain ⟨h,g⟩ := baseTest resetSlot hp.two_le l (true::false::false::false::r)
  rw [h.zero.mpr hp] at g
  have bridge : Go program 8 (R 3 (false::firstWord p l)
      (false::true::false::false::false::r)) (report p 1 l r) := by rfl
  exact (g.plus bridge).plus (pack hp.pos 1 l r)

theorem join (hp : p.Prime) (hq : q.Prime) :
    run program (Long.pair p q) (joinTime p q)=some (Long.pair (p+q+1) 1) := by
  have g := iterate_sound (joinZ (k:=0) hp hq.two_le hq [] [])
  change run program (view (pairZ p q [] [false,false])) (joinTime p q)=
    some (view (pairZ (p+q+1) 1 [] [])) at g
  rwa [viewPair hp.pos q allZero_nil (allZero_cons (allZero_cons allZero_nil)),
    viewPair (by omega : 1≤p+q+1) 1 allZero_nil allZero_nil] at g

theorem bump (hp : p.Prime) :
    run program (Long.pair p 1) (bumpTime p)=some (Long.pair (p+2) 1) := by
  have g := iterate_sound (bumpZ hp [] [])
  rwa [viewPair hp.pos 1 allZero_nil (allZero_cons (allZero_cons allZero_nil)),
    viewPair (by omega : 1≤p+2) 1 allZero_nil allZero_nil] at g

theorem left (hp : 2≤p) (bad : ¬p.Prime) (q : ℕ) :
    run program (Long.pair p q) (leftTime p)=some (Long.pair (p-1) (q+1)) := by
  have g := iterate_sound (leftFail resetSlot hp bad q 0 [] [])
  change run program (view (pairZ p q [] [false])) (leftTime p)=
    some (view (pairZ (p-1) (q+1) [] [false])) at g
  rwa [viewPair (by omega : 1≤p) q allZero_nil (allZero_cons allZero_nil),
    viewPair (by omega : 1≤p-1) (q+1) allZero_nil (allZero_cons allZero_nil)] at g

end TM17.Gap
#print axioms TM17.Gap.pack
#print axioms TM17.Gap.joinZ
#print axioms TM17.Gap.bumpZ
#print axioms TM17.Gap.join
#print axioms TM17.Gap.bump
#print axioms TM17.Gap.left
