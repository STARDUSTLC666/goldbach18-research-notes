import TickSeries
/-! A stand-alone final cell needs only the bit that is erased.
The missing right marker exposes the infinite blank tail. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace TM17.Three.Count.Cells
variable {n k t q : ℕ} {x y : Tape 16}
def dead (x : Tape 16) := ∃ t, run table (view x) t=none

theorem moveDead (g : Go table t x y) : dead x ↔ dead y := by
  have a := iterate_sound g
  constructor
  · rintro ⟨s,h⟩
    have b : run table (view x) (t+s)=none := by
      rw [Nat.add_comm,run_add,h];rfl
    rw [run_add,a] at b
    exact ⟨s,b⟩
  rintro ⟨s,h⟩
  exact ⟨t+s,by rw [run_add,a]; exact h⟩

def short : ℕ → Bits
  | 0 => zero 4 []
  | 1 => [false,false,true,false]
  | k+2 => fresh (short (k+1))

theorem markLast (u : ℕ) (l : Bits) :
    Go table (16+44*u) (start l (used u (short 1)))
      (L 9 l (true::used u (short 0))) := by
  induction u generalizing l with
  | zero => cases l <;> rfl
  | succ u ih =>
    have path := ((passOne l _).plus (ih (filled l))).plus (backOne l _)
    exact path.time (by omega)

theorem shortLive (l : Bits) : ¬dead (start l (short 0)) := by
  have eq : view (start l (short 0))=view (start l []) := by
    refine Prod.ext rfl ?_
    funext i
    cases i with
    | negSucc i => rfl
    | ofNat i =>
      match i with
      | 0 | 1 | 2 | 3 | j+4 => rfl
  rintro ⟨i,h⟩
  rw [eq] at h
  have path := iterate_sound (drift l i)
  rw [run_add,h] at path
  contradiction

theorem shortTest (m : ℕ) (hq : 2≤q) (k u : ℕ) (l : Bits) :
    dead (point (m+1) q l (used u (short k))) ↔ (good m q).length ≤ k := by
  induction m generalizing q k u with
  | zero =>
    constructor
    · exact fun _ => Nat.zero_le _
    intro _
    have g := stop (by omega : 1≤q+1) l (used u (short k))
    exact ⟨2, (afterStop (iterate_sound g) (undefined _ _ _)).mpr (by decide)⟩
  | succ m ih =>
    rw [good]
    by_cases both : (m+2).Prime ∧ q.Prime
    · rw [ite_eq_left both,List.length_cons]
      cases k with
      | zero =>
        have path := (accept both.1 both.2 l _).plus (skipAll u _ (short 0))
        rw [moveDead path]
        exact iff_of_false (shortLive _) (by omega)
      | succ k =>
        rw [Nat.succ_le_succ_iff]
        cases k with
        | zero =>
          have path := ((accept both.1 both.2 l _).plus (markLast u _)).plus
            (reenter both.1.two_le q l (used u (short 0)))
          exact (moveDead path).trans (ih (by omega : 2≤q+1) 0 u)
        | succ k =>
          have path := advanceCount both.1 both.2 u l (short (k+1))
          exact (moveDead path).trans (ih (by omega : 2≤q+1) (k+1) (u+1))
    rw [ite_eq_right both]
    exact (moveDead (miss (by omega : 2≤m+2) hq both l _)).trans
      (ih (by omega : 2≤q+1) k u)

def compact (n k : ℕ) := lift swap (view (start [] (frame n (short k))))

theorem shortThreshold (hn : 4≤n) :
    (∃ t,HaltAt normalized (compact n k) t) ↔ count n ≤ k := by
  unfold compact normalized
  simp only [liftHalt swap swap undo,haltExists]
  have path := load hn [] (short k)
  rw [show n-2=n-3+1 by omega] at path
  exact (moveDead path).trans (shortTest (n-3) (by decide : 2≤2) k 0 [])

theorem shortMarks (n k : ℕ) :
    1+(frame n (short k)).count true = 4 + (2*k-1) := by
  have e : (short k).count true=2*k-1 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      cases k with
      | zero => rfl
      | succ k => rw [short];simp [fresh,ih];omega
  unfold frame
  simp only [List.count_cons,zeroMarks,e]
  simp
  omega

end TM17.Three.Count.Cells
#print axioms TM17.Three.Count.Cells.shortThreshold
#print axioms TM17.Three.Count.Cells.shortMarks
