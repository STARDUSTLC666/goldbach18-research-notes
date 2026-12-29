import BeaconFinite
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Factorial.Basic
/-! An optional two-cell reset on the unchanged Beacon17 table.
This extension adapts the transfer and row inductions in BeaconStep
and BeaconLine by STARDUSTLC666. The exceptional intermediate right
argument 1 is never tested when the left argument n+1 is composite.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace TM17.Beacon
variable {p q n k : ℕ}

def short (r : Bits) := true::true::r

/-- The ordinary shortened divisor test lands two cells earlier in the
right component. Its left component is unchanged. -/
theorem transferOne (hq : 2≤q) (he : 2 ∣ p+q) (l : Bits) :
    ∃ x, 0<x ∧ x≤q ∧ x+1 ∣ p+q+2 ∧
      (∀ d, x+1<d → d≤q+1 → ¬d ∣ p+q+2) ∧
      ∀ r, Go machine (transferTime p q x) (accepted p q l (short r))
        (point (p+q+1) 1 l r) := by
  have witness (r : Bits) := bounded q p (p+q+2) (by omega) (true::l) (false::short r)
  obtain ⟨x,⟨dv,bd,maximal⟩,_⟩ := witness []
  have pos : 0<x := by
    by_contra! h
    exact maximal 2 (by omega) (by omega) (by omega)
  refine ⟨x,pos,bd,dv,maximal,?_⟩
  intro r
  obtain ⟨y,⟨dy,by',my⟩,g⟩ := witness r
  rcases lt_trichotomy y x with lt|rfl|gt
  · exact (my (x+1) (by omega) (by omega) dv).elim
  · have h1 := (reload p q l (short r)).plus g
    have h2 := h1.plus (seek pos (by omega) _ _)
    have h3 := h2.plus (oneMark (p+q+2) (true::l) (short r))
    exact h3.plus (reset (by omega : 3≤p+q+2) _ _)
  exact (maximal (y+1) (by omega) (by omega) dy).elim

def transferTimeTwo (p q x : ℕ) :=
  transferTime p q x + leftTime (p+q+1) + leftTime (p+q)

theorem transferTwo (hq : 2≤q) (hn : 6≤p+q) (he : 2 ∣ p+q)
    (guard : ¬(p+q+1).Prime) (l : Bits) :
    ∃ x, 0<x ∧ x≤q ∧ x+1 ∣ p+q+2 ∧
      (∀ d, x+1<d → d≤q+1 → ¬d ∣ p+q+2) ∧
      ∀ r, Go machine (transferTimeTwo p q x) (accepted p q l (short r))
        (point (p+q-1) 3 l r) := by
  obtain ⟨x,a,b,c,d,f⟩ := transferOne hq he l
  have bad : ¬(p+q).Prime := fun h =>
    (Nat.prime_def_lt'.mp h).2 2 (by decide) (by omega) he
  refine ⟨x,a,b,c,d,fun r => ?_⟩
  have g := leftComposite (by omega : 3≤p+q+1) guard 1 l r
  exact ((f r).plus g).plus (leftComposite (by omega : 3≤p+q) bad 2 l r)

theorem successTwo (hp : p.Prime) (hq : q.Prime) (hn : 6≤p+q) (he : 2 ∣ p+q)
    (guard : ¬(p+q+1).Prime) (l : Bits) :
    ∃ t, 0<t ∧ ∀ r, Go machine t (point p q l (short r)) (point (p+q-1) 3 l r) := by
  obtain ⟨x,_,_,_,_,g⟩ := transferTwo hq.two_le hn he guard l
  exact ⟨_,by unfold bothTime transferTimeTwo;omega,fun r => (doublePrime hp hq _ _).plus (g r)⟩

theorem completeTwo (hp : 2≤p) (hq : 2≤q) (hn : 6≤p+q) (he : 2 ∣ p+q)
    (guard : ¬(p+q+1).Prime) (yes : Remaining p q) (l : Bits) :
    ∃ t, 0<t ∧ ∀ r, Go machine t (point p q l (short r)) (point (p+q-1) 3 l r) := by
  induction p using Nat.strong_induction_on generalizing q with
  | ind p ih =>
    by_cases ok : p.Prime ∧ q.Prime
    · exact successTwo ok.1 ok.2 hn he guard l
    have large : 3≤p := by
      by_contra! small
      obtain ⟨a,b,ha,hb,e,le⟩ := yes
      have := ha.two_le
      exact ok ⟨(show a=p by omega) ▸ ha,(show b=q by omega) ▸ hb⟩
    obtain ⟨i,hi,first⟩ := decline large hq ok l
    have eq : p-1+(q+1)=p+q := by omega
    obtain ⟨j,hj,last⟩ := ih (p-1) (by omega) (q:=q+1)
      (by omega) (by omega) (by omega) (by omega)
      (by rw [eq];exact guard) ((remove hp ok).mp yes)
    rw [eq] at last
    exact ⟨i+j,by omega,fun r => (first _).plus (last r)⟩

theorem rowTwo (hn : 6≤n) (he : 2∣n) (guard : ¬(n+1).Prime) (yes : Has n) :
    ∃ t, 0<t ∧ ∀ r, Go machine t (entry n (short r)) (entry (n+2) r) := by
  have eq : n-3+3=n := by omega
  have g := completeTwo (p:=n-3) (q:=3) (by omega) (by decide)
    (by omega) (by omega) (by rw [eq];exact guard) ((start hn).mpr yes) []
  rw [show n-3+3-1=n+2-3 by omega] at g
  exact g

/-- Every right suffix is permitted. Only a finite run of ones is needed. -/
theorem rowsTwo (hn : 6≤n) (he : 2∣n) (guard : ∀ j<k, ¬(n+2*j+1).Prime)
    (yes : ∀ j<k, Has (n+2*j)) :
    ∃ t, k≤t ∧ ∀ r, Go machine t (entry n (one (2*k) r)) (entry (n+2*k) r) := by
  induction k generalizing n with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero]
    exact ⟨0,le_rfl,fun r => Go.refl _ _⟩
  | succ k ih =>
    obtain ⟨i,hi,first⟩ := rowTwo hn he (guard 0 (by omega)) (yes 0 (by omega))
    have rest (j : ℕ) (hj : j<k) : Has (n+2+2*j) := by
      rw [show n+2+2*j=n+2*(j+1) by omega]
      exact yes (j+1) (by omega)
    have moreGuard (j : ℕ) (hj : j<k) : ¬(n+2+2*j+1).Prime := by
      rw [show n+2+2*j=n+2*(j+1) by omega]
      exact guard (j+1) (by omega)
    obtain ⟨j,hj,last⟩ := ih (n:=n+2) (by omega) (by omega) moreGuard rest
    rw [show n+2*(k+1)=n+2+2*k by omega,show 2*(k+1)=2*k+2 by omega]
    exact ⟨i+j,by omega,fun r => (first _).plus (last r)⟩

/-- A successful block or an actual halt in its first failed row.
Both times are uniform in the exterior suffix. -/
def BatchTwo (n k : ℕ) : Prop :=
  ((∀ j<k, Has (n+2*j)) ∧
    ∃ t, k≤t ∧ ∀ r, Go machine t (entry n (one (2*k) r)) (entry (n+2*k) r)) ∨
  (∃ j, j<k ∧ (∀ i<j, Has (n+2*i)) ∧ ¬Has (n+2*j) ∧
    ∃ t, j≤t ∧ ∀ r, HaltAt (view (entry n (one (2*k) r))) t)

theorem batchTwo (hn : 6≤n) (he : 2∣n) (guard : ∀ j<k, ¬(n+2*j+1).Prime) :
    BatchTwo n k := by
  classical
  by_cases bad : ∃ j, j<k ∧ ¬Has (n+2*j)
  · let j := Nat.find bad
    obtain ⟨lt,no⟩ : j<k ∧ ¬Has (n+2*j) := Nat.find_spec bad
    have yes (i : ℕ) (small : i<j) : Has (n+2*i) := by
      by_contra h
      exact Nat.find_min bad small ⟨by omega,h⟩
    obtain ⟨t,low,g⟩ := rowsTwo hn he (fun i h => guard i (by omega)) yes
    obtain ⟨u,stop⟩ := failure (by omega) (by omega) no
    refine Or.inr ⟨j,lt,yes,no,t+u,by omega,fun r => ?_⟩
    have e : one (2*k) r=one (2*j) (one (2*(k-j)) r) := by
      unfold one
      rw [rep_add,show 2*j+2*(k-j)=2*k by omega]
    rw [e]
    exact liftHalt (g _) (stop _)
  have yes (j : ℕ) (lt : j<k) : Has (n+2*j) := by
    by_contra no
    exact bad ⟨j,lt,no⟩
  exact Or.inl ⟨yes,rowsTwo hn he guard yes⟩

/-- Arbitrarily far out there are arbitrarily long eligible blocks.
No Goldbach assumption is needed to get the block and the dichotomy.
Only the first branch of BatchTwo asserts traversal of every row. -/
theorem longTwo (limit k : ℕ) :
    ∃ n, limit<n ∧ 6≤n ∧ 2∣n ∧
      (∀ j<k, ¬(n+2*j+1).Prime) ∧ BatchTwo n k := by
  let m := (2*(limit+3)) * (2*k+1).factorial
  have large : 2*(limit+3)≤m :=
    Nat.le_mul_of_pos_right _ (Nat.factorial_pos (2*k+1))
  have even : 2 ∣ m := dvd_mul_of_dvd_left (dvd_mul_right 2 (limit+3)) _
  have guard (j : ℕ) (lt : j<k) : ¬(m+2+2*j+1).Prime := by
    let d := 2*j+3
    have dm : d ∣ m := dvd_trans
      (Nat.dvd_factorial (by unfold d;omega : 0<d) (by unfold d;omega : d≤2*k+1))
      (dvd_mul_left (2*k+1).factorial _)
    have div : d ∣ m+2+2*j+1 := by
      rw [show m+2+2*j+1=m+d by unfold d;omega]
      exact Nat.dvd_add dm (dvd_refl d)
    intro prime
    exact (Nat.prime_def_lt'.mp prime).2 d (by unfold d;omega) (by unfold d;omega) div
  exact ⟨m+2,by omega,by omega,by omega,guard,batchTwo (by omega) (by omega) guard⟩


/-- With a zero exterior, the last successful row eventually drifts.
Thus k pairs of ones test precisely k+1 consecutive even rows. -/
theorem finiteTwoIff (hn : 6≤n) (he : 2∣n) (guard : ∀ j<k, ¬(n+2*j+1).Prime) :
    (∃ t, HaltAt (view (entry n (one (2*k) []))) t) ↔ ∃ i≤k, ¬Has (n+2*i) := by
  constructor
  · rintro ⟨t,g⟩
    by_contra! good
    obtain ⟨u,_,path⟩ := rowsTwo hn he guard (fun i h => good i h.le)
    have rem := (start (n:=n+2*k) (by omega)).mpr (good k le_rfl)
    have last := lastLine (by omega : 2≤n+2*k-3) (by decide : 2≤3) (by omega) rem []
    exact (last.earlier (path [])).noStop t g
  rintro ⟨i,le,bad⟩
  rcases batchTwo hn he guard with ⟨all,u,_,path⟩|⟨_,_,_,_,t,_,stop⟩
  · have eq : i=k := by
      by_contra ne
      exact bad (all i (by omega))
    subst i
    obtain ⟨t,stop⟩ := failure (by omega) (by omega) bad
    exact ⟨u+t,liftHalt (path []) (stop [])⟩
  exact ⟨t,stop []⟩

theorem longTwoIff (limit k : ℕ) :
    ∃ n, limit<n ∧ 6≤n ∧ 2∣n ∧
      ((∃ t, HaltAt (view (entry n (one (2*k) []))) t) ↔ ∃ i≤k, ¬Has (n+2*i)) := by
  obtain ⟨n,lt,hn,he,g,_⟩ := longTwo limit k
  exact ⟨n,lt,hn,he,finiteTwoIff hn he g⟩

private abbrev primeCheck (m : ℕ) : Prop :=
  2≤m ∧ ∀ d : Fin (m.sqrt+1), 2≤d.val → ¬d.val ∣ m

private theorem primeCheckIff (m : ℕ) : primeCheck m ↔ m.Prime := by
  rw [Nat.prime_def_le_sqrt]
  exact ⟨fun h => ⟨h.1,fun d a b => h.2 ⟨d,by omega⟩ a⟩,
    fun h => ⟨h.1,fun d a => h.2 d.val a (by omega)⟩⟩

/- A concrete block with every Goldbach witness supplied.
From the standard row 1328, 32 consecutive ones suffice for sixteen
successful transfers in steps of two, with arbitrary further data. -/
set_option maxHeartbeats 15000000 in
set_option maxRecDepth 32768 in
theorem sixteenTwo :
    ∃ t, 16≤t ∧ ∀ r, Go machine t (entry 1328 (one 32 r)) (entry 1360 r) := by
  let q := fun i : ℕ => [7,3,5,7,17,11,13,23,17,19,29,23,31,47,29,31][i]?.getD 0
  have cert : ∀ j : Fin 16, ¬primeCheck (1328+2*j.val+1) ∧
      primeCheck (1328+2*j.val-q j.val) ∧ primeCheck (q j.val) ∧ q j.val≤1328+2*j.val := by
    unfold q
    decide +kernel
  have yes (i : ℕ) (lt : i<16) : Has (1328+2*i) := by
    obtain ⟨_,a,b,c⟩ := cert ⟨i,lt⟩
    exact ⟨_,_,(primeCheckIff _).mp a,(primeCheckIff _).mp b,Nat.sub_add_cancel c⟩
  exact rowsTwo (n:=1328) (k:=16) (by decide) (by decide)
    (fun i lt h => (cert ⟨i,lt⟩).1 ((primeCheckIff _).mpr h)) yes

end TM17.Beacon
#print axioms TM17.Beacon.transferOne
#print axioms TM17.Beacon.transferTwo
#print axioms TM17.Beacon.completeTwo
#print axioms TM17.Beacon.rowTwo
#print axioms TM17.Beacon.rowsTwo
#print axioms TM17.Beacon.batchTwo
#print axioms TM17.Beacon.longTwo
#print axioms TM17.Beacon.sixteenTwo
#print axioms TM17.Beacon.finiteTwoIff
#print axioms TM17.Beacon.longTwoIff
