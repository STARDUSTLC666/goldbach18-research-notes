import ShuttleWatch
/-!
Modified from skayla2007's submission, developed with OpenAI Codex,
in CGandGameEngineLearner/goldbach-proofs (Apache-2.0), revision
72da4dbca55f66fa6244700cfb5bf848726a9e13. See NOTICE for the earlier
skayla2007 and Google DeepMind Cryptids work. Reworked from SplitBase,
SplitTrial and SplitJoin for a 17-state sparse representation on a blank
zero tape. The right boundary now consists of three ones. E is merged into M,
freeing E to search for the terminal triple. This is a local machine.
-/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace TM17.Shuttle
open Split (sweepCost passCost trialCost hit Marker mark testTime)
def trial (e t : ℕ) (l r : Bits) : Tape 17 :=
  R 1 (zero (e+1) (true::zero (t+1) (true::l))) (true::r)

def counter (a b s t : ℕ) (l r : Bits) : Tape 17 :=
  L 8 (zero t (true::l)) (zero s (true::zero b (true::zero a (true::r))))



theorem beginTrial (e t : ℕ) (l r : Bits) :
    Track (e+4) (trial e t l r) (counter 0 e 1 t l r) := by
  let x := true::zero (t+1) (true::l)
  let y := true::true::r
  have start : Track 2 (trial e t l r) (L 6 (zero e x) y) := rfl
  have scan := Track.sweepL (show act table 6 false=some (false,false,6) from rfl) (by decide) e x y
  have last : Track 2 (L 6 x (zero e y)) (counter 0 e 1 t l r) := rfl
  exact ((start.plus scan).plus last).time (by omega)

def back (a b s t : ℕ) (l r : Bits) : Tape 17 :=
  L 6 (zero b (true::one s (zero (t+1) (true::l)))) (true::zero a (true::r))

theorem returnSweep (a b s t : ℕ) (l r : Bits) :
    Track (b+s+2) (back a b s t l r) (counter a b (s+1) t l r) := by
  let x := zero (t+1) (true::l)
  let y := true::zero a (true::r)
  have g := Track.sweepL (show act table 6 false=some (false,false,6) from rfl) (by decide)
    b (true::one s x) y
  have shift : Track 1 (L 6 (true::one s x) (zero b y))
      (L 7 (one s x) (true::zero b y)) := rfl
  have h := Track.sweepL (show act table 7 true=some (false,false,7) from rfl) (by decide)
    s x (true::zero b y)
  have finish : Track 1 (L 7 x (zero s (true::zero b y)))
      (counter a b (s+1) t l r) := rfl
  exact (((g.plus shift).plus h).plus finish).time (by omega)

theorem increment (a b s t : ℕ) (l r : Bits) :
    Track (2*(s+b)+7)
      (counter a (b+1) s (t+1) l r) (counter (a+1) b (s+1) t l r) := by
  let x := zero (t+1) (true::l)
  let y := true::zero a (true::r)
  have first : Track 1 (counter a (b+1) s (t+1) l r)
      (R 11 x (zero s (true::zero (b+1) y))) := rfl
  have scan := Track.sweepR (show act table 11 false=some (true,true,11) from rfl) (by decide)
    s x (true::zero (b+1) y)
  have shift : Track 1 (R 11 (one s x) (true::zero (b+1) y))
      (R 5 (true::one s x) (zero (b+1) y)) := rfl
  have advance := Track.sweepR (show act table 5 false=some (false,true,5) from rfl) (by decide)
    (b+1) (true::one s x) y
  have bridge : Track 2 (R 5 (zero (b+1) (true::one s x)) y)
      (back (a+1) b s t l r) := rfl
  have path := (((first.plus scan).plus shift).plus advance).plus bridge
  exact (path.plus (returnSweep (a+1) b s t l r)).time (by omega)

theorem wrap (a s t : ℕ) (l r : Bits) :
    Track (2*(s+a)+9)
      (counter a 0 s (t+1) l r) (counter 0 a (s+1) t l r) := by
  let x := zero (t+1) (true::l)
  let y := true::true::zero a (true::r)
  have first : Track 1 (counter a 0 s (t+1) l r)
      (R 11 x (zero s y)) := rfl
  have scan := Track.sweepR (show act table 11 false=some (true,true,11) from rfl) (by decide)
    s x y
  have shift : Track 4 (R 11 (one s x) y)
      (R 1 (false::true::one s x) (zero a (true::r))) := rfl
  have advance := Track.sweepR (show act table 1 false=some (false,true,1) from rfl) (by decide)
    a (false::true::one s x) (true::r)
  rw [rep_push] at advance
  have bridge : Track 2 (R 1 (zero (a+1) (true::one s x)) (true::r))
      (back 0 a s t l r) := rfl
  have path := (((first.plus scan).plus shift).plus advance).plus bridge
  exact (path.plus (returnSweep 0 a s t l r)).time (by omega)

theorem count (e i t : ℕ) (l r : Bits) :
    Track (sweepCost e i) (counter 0 e 1 (t+i) l r)
      (counter (i%(e+1)) (e-i%(e+1)) (i+1) t l r) := by
  induction i generalizing t with
  | zero =>
    rw [Nat.zero_mod,Nat.sub_zero]
    rfl
  | succ i ih =>
    rw [sweepCost, show t+(i+1)=t+1+i by omega,←Nat.mod_add_mod i (e+1) 1]
    have h := ih (t+1)
    have bound := Nat.mod_lt i (by omega : 0<e+1)
    by_cases edge : i%(e+1)=e
    · rw [ite_eq_left edge,edge,Nat.mod_self,Nat.sub_zero]
      rw [edge,Nat.sub_self] at h
      exact h.plus (wrap e (i+1) t l r)
    · rw [ite_eq_right edge,Nat.mod_eq_of_lt (by omega : i%(e+1)+1<e+1),
        show e-(i%(e+1)+1)=e-i%(e+1)-1 by omega]
      rw [show e-i%(e+1)=e-i%(e+1)-1+1 by omega] at h
      exact h.plus (increment _ _ _ _ l r)

theorem pass (e t : ℕ) (l r : Bits) :
    Track (passCost e t) (trial e t l r)
      (counter (t%(e+1)) (e-t%(e+1)) (t+1) 0 l r) := by
  have h := count e t 0 l r
  rw [Nat.zero_add] at h
  exact (beginTrial e t l r).plus h

def gate (n a : ℕ) (l r : Bits) : Tape 17 :=
  R 3 (zero (n-a+1) (true::l)) (zero a (true::r))

theorem found (a s : ℕ) (l r : Bits) :
    Track (s+3) (counter a 0 s 0 l r) (gate (a+s+1) a l r) := by
  let y := true::true::zero a (true::r)
  have start : Track 1 (counter a 0 s 0 l r)
      (R 0 (true::l) (zero s y)) := rfl
  have scan := Track.sweepR (show act table 0 false=some (false,true,0) from rfl) (by decide)
    s (true::l) y
  have stop : Track 2 (R 0 (zero s (true::l)) y)
      (R 3 (zero (s+2) (true::l)) (zero a (true::r))) := rfl
  unfold gate
  rw [show a+s+1-a+1=s+2 by omega]
  exact ((start.plus scan).plus stop).time (by omega)

theorem retry (a b s : ℕ) (l r : Bits) :
    Track (a+b+s+4) (counter a (b+1) s 0 l r) (trial (a+b) s l r) := by
  let tail := true::zero a (true::r)
  let y := true::zero (b+1) tail
  have start : Track 1 (counter a (b+1) s 0 l r)
      (R 0 (true::l) (zero s y)) := rfl
  have scan := Track.sweepR (show act table 0 false=some (false,true,0) from rfl) (by decide)
    s (true::l) y
  let x := true::zero (s+1) (true::l)
  have bridge : Track 2 (R 0 (zero s (true::l)) y)
      (R 13 x (zero b tail)) := rfl
  have first := Track.sweepR (show act table 13 false=some (false,true,13) from rfl) (by decide)
    b x tail
  have shift : Track 1 (R 13 (zero b x) tail)
      (R 1 (zero (b+1) x) (zero a (true::r))) := rfl
  have last := Track.sweepR (show act table 1 false=some (false,true,1) from rfl) (by decide)
    a (zero (b+1) x) (true::r)
  unfold zero at last
  rw [rep_add] at last
  have path := (((start.plus scan).plus bridge).plus first).plus shift
  exact (path.plus last).time (by omega)

theorem trials (e t n : ℕ) (eq : e+t+2=n)
    (past : ∀ d, e+1<d → d<n → ¬d ∣ n) (l r : Bits) :
    ∃ a, Marker n a ∧ Track (trialCost e t) (trial e t l r) (gate n a l r) := by
  induction e generalizing t with
  | zero =>
    have h := pass 0 t l r
    rw [show t%(0+1)=0 by exact Nat.mod_one t] at h
    have out := found 0 (t+1) l r
    rw [show 0+(t+1)+1=n by omega] at out
    exact ⟨0,⟨one_dvd n,by omega,past⟩,h.plus out⟩
  | succ e ih =>
    have h := pass (e+1) t l r
    rw [trialCost]
    by_cases edge : t%(e+2)=e+1
    · rw [ite_eq_left edge]
      rw [edge,Nat.sub_self] at h
      have out := found (e+1) (t+1) l r
      rw [show e+1+(t+1)+1=n by omega] at out
      have dvd : e+2 ∣ n := by rw [←eq]; exact (hit _ _).mpr edge
      exact ⟨e+1,⟨dvd,by omega,past⟩,h.plus out⟩
    · rw [ite_eq_right edge]
      have past' : ∀ d, e+1<d → d<n → ¬d ∣ n := by
        intro d gt lt
        by_cases same : d=e+2
        · rw [same,←eq,hit]
          exact edge
        exact past d (by omega) lt
      obtain ⟨a,mark,rest⟩ := ih (t+1) (by omega) past'
      have bound := Nat.mod_lt t (by omega : 0<e+2)
      have move := retry (t%(e+2)) (e-t%(e+2)) (t+1) l r
      rw [show t%(e+2)+(e-t%(e+2))=e by omega] at move
      rw [show e+1-t%(e+2)=e-t%(e+2)+1 by omega] at h
      exact ⟨a,mark,(h.plus (move.plus rest)).time (by omega)⟩

variable {n p q : ℕ}
theorem test (hn : 2≤n) (l r : Bits) :
    Marker n (mark n) ∧
    Track (testTime n) (trial (n-2) 0 l r) (gate n (mark n) l r) := by
  obtain ⟨a,h,g⟩ := trials (n-2) 0 n (by omega) (by intros;omega) l r
  have eq : mark n=a := by unfold mark;rw [←h.size];rfl
  rw [eq]
  exact ⟨h,g⟩

def pair (p q : ℕ) (l r : Bits) : Tape 17 :=
  R 1 (zero (p-1) (true::false::true::l)) (true::zero (q+1) (true::true::true::false::r))

theorem left (hp : 2≤p) (q : ℕ) (l r : Bits) :
    Track (testTime p) (pair p q l r)
      (gate p (mark p) l (zero (q+1) (true::true::true::false::r))) := by
  have g := (test hp l (zero (q+1) (true::true::true::false::r))).2
  unfold trial at g
  rw [show p-2+1=p-1 by omega] at g
  exact g

theorem rightEntry (p : ℕ) (hq : 2≤q) (l r : Bits) :
    Track (q+2) (gate p 0 l (zero (q+1) (true::true::true::false::r)))
      (trial (q-2) 0 (zero (p+1) (true::l)) (true::true::false::r)) := by
  obtain ⟨e,rfl⟩ : ∃ e,q=e+2 := ⟨q-2,by omega⟩
  let x := true::false::true::zero (p+1) (true::l)
  have start : Track 3 (gate p 0 l (zero (e+2+1) (true::true::true::false::r)))
      (R 1 x (zero (e+1) (true::true::true::false::r))) := rfl
  have sweep := Track.sweepR (show act table 1 false=some (false,true,1) from rfl) (by decide)
    (e+1) x (true::true::true::false::r)
  exact (start.plus sweep).time (by omega)

theorem right (hp : p.Prime) (hq : 2≤q) (l r : Bits) :
    Track (testTime p+(q+2)+testTime q) (pair p q l r)
      (gate q (mark q) (zero (p+1) (true::l)) (true::true::false::r)) := by
  have g := left hp.two_le q l r
  rw [(test hp.two_le l r).1.zero.mpr hp] at g
  exact (g.plus (rightEntry p hq l r)).plus (test hq _ _).2

end TM17.Shuttle
#print axioms TM17.Shuttle.test
#print axioms TM17.Shuttle.left
#print axioms TM17.Shuttle.right


