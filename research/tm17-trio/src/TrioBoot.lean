import TrioRow
/-! The start scans a unidirectional sequence of blanks. N erases the first
mark. The following blank lies under B before the two right-side symbols. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace TM17.Trio

def bits (p q : ℕ) (i : ℤ) := decide (i=(p:ℤ)+1 ∨ ((p:ℤ)+3≤i ∧ i≤(p:ℤ)+2+q))

def startZ (p q : ℕ) : Tape 17 :=
  R 8 [false,false]
    (zero (p+1) (true::false::one q [false,false]))

theorem readStart (p q : ℕ) : view (startZ p q)=(8,bits p q) := by
  refine Prod.ext rfl ?_
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [bits,decide_eq_true_eq]
  cases i with
  | negSucc j =>
    exact iff_of_false
      (by change (zero 2 [])[j]?.getD false≠true;rw [allZero_zero 2 allZero_nil j];decide)
      (by omega)
  | ofNat j =>
    rw [show Int.ofNat j=(j:ℤ) from rfl]
    cases j with
    | zero => exact iff_of_false (by change ¬(false=true); decide) (by omega)
    | succ j =>
      change (zero p (one 1 (zero 1 (one q (zero 2 [])))))[j]?.getD false=true ↔ _
      simp [zero,one,read_rep]
      omega

theorem boot {p : ℕ} (hp : 2≤p) (q : ℕ) :
    run table (8,bits p q) (p+2)=some (pair p q) := by
  obtain ⟨k,rfl⟩ : ∃ k,p=k+2 := ⟨p-2,by omega⟩
  let x := [true,true,false,false,false]
  let y := true::false::one q [false,false]
  have a : Go table 3 (startZ (k+2) q) (R 13 x (zero k y)) := rfl
  have b := Go.sweepR (show act table 13 false=some (false,true,13) from rfl) k x y
  have c : Go table 1 (R 13 (zero k x) y) (pairZ (k+2) q [] []) := rfl
  have f := iterate_sound (((a.plus b).plus c).time (show 3+k+1=k+2+2 by omega))
  rw [readStart,viewPair _ _ (by omega) allZero_nil allZero_nil] at f
  exact f

def three (n : ℕ) (i : ℤ) :=
  decide (i=(n:ℤ)-1 ∨ i=(n:ℤ)+1 ∨ i=(n:ℤ)+2)
def single (n : ℕ) (i : ℤ) := decide (i=(n:ℤ)+1)

theorem launch (n : ℕ) (hn : 4≤n) : run table (8,three n) n=some (pair (n-2) 2) := by
  have h : bits (n-2) 2=three n := by
    funext i
    apply Bool.eq_iff_iff.mpr
    simp only [bits,three,decide_eq_true_eq]
    omega
  have b := boot (show 2≤n-2 by omega) 2
  rwa [h,show n-2+2=n by omega] at b

theorem tiny (n : ℕ) (hn : 4≤n) : run table (8,single n) (n+2)=some (pair n 0) := by
  have h : bits n 0=single n := by
    funext i
    apply Bool.eq_iff_iff.mpr
    simp only [bits,single,decide_eq_true_eq]
    omega
  rw [←h]
  exact boot (by omega) _

theorem threeIff (n : ℕ) (hn : 4≤n) (even : n%2=0) :
    Dies (8,three n) ↔ ¬Has n := (detected (launch n hn)).trans (complete n hn even)

theorem singleIff (n : ℕ) (hn : 4≤n) (even : n%2=0) :
    Dies (8,single n) ↔ (n-1).Prime ∨ ¬Has n :=
  (detected (tiny n hn)).trans (oneResult n hn even)

def adaptive (n : ℕ) := if (n-1).Prime then three n else single n

theorem adaptiveIff (n : ℕ) (hn : 4≤n) (even : n%2=0) :
    Dies (8,adaptive n) ↔ ¬Has n := by
  unfold adaptive
  split
  · exact threeIff n hn even
  · rename_i h
    rw [singleIff n hn even,or_iff_right h]

theorem realBlank (t : ℕ) : run table (blank 8) t≠none := by
  have aux : ∀ k, ∃ c, run table (blank 8) (3+k)=some c ∧ c.1=13 ∧
      ∀ i : ℤ, 0≤i → c.2 i=false := by
    intro k
    induction k with
    | zero =>
      refine ⟨_,rfl,rfl,?_⟩
      intro i hi
      change (if i+1=0 then true else if i+1+1=0 then true else if i+1+1+1=0 then false else false)=false
      simp [show i+1≠0 by omega,show i+1+1≠0 by omega]
    | succ k ih =>
      obtain ⟨⟨s,b⟩,f,e,w⟩ := ih
      change s=13 at e
      subst s
      rw [show 3+k.succ=3+k+1 by omega,run_add,f]
      change ∃ c, step table (13,b)=some c ∧ _
      change ∀ i : ℤ, 0≤i → b i=false at w
      unfold step
      simp only [w 0 (by omega), Bool.false_eq_true, ite_false]
      refine ⟨_,rfl,rfl,?_⟩
      intro i hi
      change (if i+1=0 then false else b (i+1))=false
      simp [w (i+1) (by omega)]
  obtain ⟨c,f,_⟩ := aux t
  intro h
  rw [Nat.add_comm,run_add,h] at f
  contradiction
end TM17.Trio
#print axioms TM17.Trio.launch
#print axioms TM17.Trio.threeIff
#print axioms TM17.Trio.singleIff
#print axioms TM17.Trio.adaptiveIff
#print axioms TM17.Trio.realBlank
