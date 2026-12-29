import BraidCompact
/-! A concrete obstruction after the success marker. Every pair
(3,q) with q an odd prime causes the stopped version to halt later. -/
set_option autoImplicit false
set_option maxHeartbeats 4700000
namespace TM17.Braid
open Split (mark)
variable (w : Wiring) {p q : ℕ}

theorem after (hp : 2≤p) (q : ℕ) (l r : Bits) :
    Go (table w) (2+q+5) (tag p q l (false::false::r)) (triple (p-1) (q+1) 0 l r) := by
  let x := false::back p l
  let y := false::true::false::false::r
  have pre : Go (table w) 2 (tag p q l (false::false::r)) (L 15 (one q x) (true::y)) := rfl
  have scan := Go.sweepL (show act (table w) 15 true=some (true,false,15) from rfl) q x (true::y)
  rw [rep_push] at scan
  exact (pre.plus scan).plus (cross w hp l (field q (field 0 (false::r))))

def addCost (p q : ℕ) := bothCost p q+1+1+(2+q+5)
theorem addField (hp : p.Prime) (hq : q.Prime) (l r : Bits) :
    Go (table w) (addCost p q) (pair p q l (false::false::r)) (triple (p-1) (q+1) 0 l r) :=
  (planted w hp hq l (false::false::r)).plus (after w hp.two_le q l r)

theorem shiftTwo (hp : 2≤p) (hq : 2≤q) (l r : Bits) :
    Go (table w) (5+(q-1)+5) (L 15 (false::one (q+1) (false::back p l)) r)
      (march (p-1) l (field q (true::r))) := by
  let x := false::back p l
  let y := false::true::r
  have pre : Go (table w) 5 (L 15 (false::one (q+1) x) r)
      (L 15 (one (q-1) x) (true::y)) := by
    obtain ⟨e,rfl⟩ : ∃ e,q=e+2 := ⟨q-2,by omega⟩
    rfl
  have scan := Go.sweepL (show act (table w) 15 true=some (true,false,15) from rfl)
    (q-1) x (true::y)
  rw [rep_push,show q-1+1=q by omega] at scan
  exact (pre.plus scan).plus (cross w hp l (one q y))

def midCost (p q : ℕ) := bothCost p q+(mark q+2+(5+(q-1)+5))
theorem tripleRight (hp : p.Prime) (hq : 2≤q) (bad : ¬q.Prime) (z : ℕ) (l r : Bits) :
    Go (table w) (midCost p q) (triple p q z l r) (triple (p-1) q (z+1) l r) := by
  obtain ⟨ha,le⟩ := positive hq bad
  have g := (inside w ha le (back p l) (one z (false::false::r))).plus
    (shiftTwo w hp.two_le hq l (field z (false::r)))
  exact (right w hp hq l (field z (false::r))).plus g

def blocked (q : ℕ) (l r : Bits) :=
  R (k:=17) 16 (true::true::false::false::l) (false::field (q+1) (field 1 (false::r)))
def stopCost (q : ℕ) := addCost 3 q+midCost 2 (q+1)+6

theorem later (hq : q.Prime) (odd : 2∣q+1) (l r : Bits) :
    Go (table w) (stopCost q) (pair 3 q l (false::false::r)) (blocked q l r) := by
  have h := hq.two_le
  have bad : ¬(q+1).Prime := fun pr =>
    (Nat.prime_def_lt'.mp pr).2 2 (by omega) (by omega) odd
  have a := addField w (p:=3) (by decide) hq l r
  have b := tripleRight w (p:=2) (by decide) (by omega) bad 0 l r
  exact (a.plus b).plus (show Go (table w) 6 (triple 1 (q+1) 1 l r)
    (blocked q l r) from rfl)

theorem falseStop (hq : q.Prime) (odd : 2∣q+1) (l r : Bits) :
    Has (3+q) ∧ run (table stopWord) (view (pair 3 q l (false::false::r)))
      (stopCost q+1)=none := by
  refine ⟨⟨3,q,by decide,hq,rfl⟩,?_⟩
  rw [run_add,iterate_sound (later stopWord hq odd l r)]
  rfl

theorem markSix :
    run (table stopWord) (view (pair 4 2 [] [false,false])) 213 =
      some (view (blocked 3 [] [])) := by
  have a := badLeft stopWord (p:=4) (by decide) (by decide) 2 [] [false,false]
  have b := later stopWord (q:=3) (by decide) (by decide) [] []
  exact iterate_sound ((a.plus b).time (m:=213) (by decide +kernel))

theorem shortAdd (hp : p.Prime) (hq : q.Prime) (l r : Bits) :
    run Compact.short (view (Compact.tape (pair p q l (false::false::r)))) (addCost p q)=
      some (view (Compact.tape (triple (p-1) (q+1) 0 l r))) :=
  Compact.lower (addField shortWord hp hq l r)
end TM17.Braid
#print axioms TM17.Braid.falseStop
#print axioms TM17.Braid.shortAdd
