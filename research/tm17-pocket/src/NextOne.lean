import NextLine
/-! One initial one. At distance r, the machine first tests r without
a second block. Four initial composite tests recover the ordinary
entry for the even row r−1. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
namespace TM17.Next
open Split (mark testTime)
variable {r n : ℕ}

def singleTape (r : ℕ) (z : Bits) : Tape 17 :=
  L 14 (zero r [true,false,false]) (zero 3 z)

def single (r : ℕ) : Config 17 :=
  (14, fun i => decide (i= -(r:ℤ)))

theorem singleCoords (hr : 1≤r) : view (singleTape r [])=single r := by
  obtain ⟨k,rfl⟩ : ∃ k,r=k+1 := ⟨r-1,by omega⟩
  refine Prod.ext rfl ?_
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [single,decide_eq_true_eq]
  cases i with
  | ofNat i =>
    have ne : (i:ℤ) ≠ -((k+1:ℕ):ℤ) := by omega
    apply iff_of_false _ ne
    cases i with
    | zero => exact (by decide : false ≠ true)
    | succ j => exact fun e => absurd ((allZero_zero 3 allZero_nil j).symm.trans e) (by decide)
  | negSucc i =>
    change (zero k (one 1 (zero 2 [])))[i]?.getD false=true ↔ _
    simp only [one,zero,read_rep]
    simp
    omega

theorem singleTrial (hr : 2≤r) (z : Bits) :
    Go machine (2*r+5) (singleTape r z)
      (trial (r-2) 0 [false] (false::false::z)) := by
  obtain ⟨k,rfl⟩ : ∃ k,r=k+2 := ⟨r-2,by omega⟩
  let x := [true,false,true,false,false]
  have scan := Go.sweepL (show act machine 14 false=some (true,false,14) from rfl)
    (k+2) [true,false,false] (zero 3 z)
  have turn : Go machine 7
      (L 14 [true,false,false] (one (k+2) (zero 3 z))) (R 1 x (one k (zero 3 z))) := rfl
  have back := Go.sweepR (show act machine 1 true=some (true,true,1) from rfl) k x (zero 3 z)
  unfold x at back
  rw [rep_push] at back
  exact ((scan.plus turn).plus back).time (by omega)

theorem singleHome (hr : 2≤r) (z : Bits) :
    Go machine (r+6)
      (L 15 [false,false] (one (r+1) (zero 3 z))) (point (r-1) 0 [] z) := by
  obtain ⟨k,rfl⟩ : ∃ k,r=k+2 := ⟨r-2,by omega⟩
  let x := [false,true,false,false]
  have start : Go machine 5 (L 15 [false,false] (one (k+2+1) (zero 3 z)))
      (R 2 x (one (k+1) (zero 3 z))) := rfl
  have scan := Go.sweepR (show act machine 2 true=some (true,true,2) from rfl)
    (k+1) x (zero 3 z)
  have last : Go machine 2 (R 2 (one (k+1) x) (zero 3 z))
      (point (k+2-1) 0 [] z) := rfl
  exact ((start.plus scan).plus last).time (by omega)

def firstTime (r : ℕ) := 2*r+5 + testTime r + rewindTime r (mark r) + (r+6)

theorem singleFirst (hr : 2≤r) (h : ¬r.Prime) (z : Bits) :
    Go machine (firstTime r) (singleTape r z) (point (r-1) 0 [] z) := by
  obtain ⟨nz,bd⟩ := positive hr h
  have start := (singleTrial hr z).plus (test hr [false] (false::false::z)).2
  exact (start.plus (rewind nz bd _ _)).plus (singleHome hr z)

def singleTime (r : ℕ) :=
  firstTime r + leftTime (r-1) + leftTime (r-2) + leftTime (r-3)

theorem singleLane (hr : 7≤r) (a : ¬r.Prime) (b : ¬(r-1).Prime)
    (c : ¬(r-2).Prime) (d : ¬(r-3).Prime) (z : Bits) :
    Go machine (singleTime r) (singleTape r z) (lane (r-1) z) := by
  have g := (singleFirst (by omega) a z).plus (leftComposite (by omega) b 0 [] z)
  rw [show r-1-1=r-2 by omega] at g
  have f := g.plus (leftComposite (by omega) c 1 [] z)
  rw [show r-2-1=r-3 by omega] at f
  unfold lane
  rw [show r-1-3=r-3-1 by omega]
  exact f.plus (leftComposite (by omega) d 2 [] z)

theorem evenComposite (hn : 4≤n) (he : 2∣n) : ¬n.Prime :=
  fun hp => (Nat.prime_def_lt'.mp hp).2 2 (by omega) (by omega) he

theorem singleBoot (hr : 7≤r) (he : 2∣r-1) (a : ¬r.Prime) (c : ¬(r-2).Prime) :
    run machine (single r) (singleTime r)=some (view (lane (r-1) [])) := by
  rw [←singleCoords (by omega : 1≤r)]
  exact iterate_sound (singleLane hr a (evenComposite (by omega) he)
    c (evenComposite (by omega) (by omega)) [])

def initial : Config 17 := (14, fun i => decide (i= -27))

theorem time27 : singleTime 27=20622 := by decide +kernel

theorem boot : run machine initial 20622=some (view (lane 26 [])) := by
  rw [←time27]
  exact singleBoot (r:=27) (by decide) (by decide) (by decide) (by decide)

end TM17.Next
#print axioms TM17.Next.singleBoot
#print axioms TM17.Next.boot
