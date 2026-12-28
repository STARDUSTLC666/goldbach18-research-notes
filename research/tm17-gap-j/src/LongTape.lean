import LongMoves
/-! # Exact outputs on the relative integer tape
A carry keeps the indicated right argument and adds a stray 1 after
the separating zero. The distinction from an ordinary decrement is
visible on the full tape, independently of any representation padding.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace TM17.Long
variable {p q : ℕ}

def pair (p q : ℕ) : Config 17 :=
  (1,fun i : ℤ => decide (i= -(p:ℤ) ∨ i= -(p:ℤ)-1 ∨ (1≤i ∧ i≤(q:ℤ))))

def carry (p q : ℕ) : Config 17 :=
  (1,fun i : ℤ => decide (i= -(p:ℤ) ∨ i= -(p:ℤ)-1 ∨
    (1≤i ∧ i≤(q:ℤ)) ∨ i=(q:ℤ)+2))

theorem viewPair (hp : 1≤p) (q : ℕ) {l r : Bits} (hl : AllZero l) (hr : AllZero r) :
    view (pairZ p q l r)=pair p q := by
  refine Prod.ext rfl ?_
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [pair,decide_eq_true_eq]
  cases i with
  | negSucc j =>
    change (rep false (p-1) (rep true 2 (zero 3 l)))[j]?.getD false=true ↔ _
    have z : ∀ k, l[k]?.getD false=false := hl
    simp [read_rep,z]
    omega
  | ofNat j =>
    rw [show Int.ofNat j=(j:ℤ) from rfl]
    cases j with
    | zero => exact iff_of_false (show ¬(false=true) by decide) (by omega)
    | succ j =>
      change (rep true q (false::r))[j]?.getD false=true ↔ _
      have z : ∀ k, (false::r)[k]?.getD false=false := allZero_cons hr
      simp [read_rep,z]
      omega

theorem viewCarry (hp : 1≤p) (q : ℕ) {l r : Bits} (hl : AllZero l) (hr : AllZero r) :
    view (pairZ p q l (true::r))=carry p q := by
  refine Prod.ext rfl ?_
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [carry,decide_eq_true_eq]
  cases i with
  | negSucc j =>
    change (rep false (p-1) (rep true 2 (zero 3 l)))[j]?.getD false=true ↔ _
    have z : ∀ k, l[k]?.getD false=false := hl
    simp [read_rep,z]
    omega
  | ofNat j =>
    rw [show Int.ofNat j=(j:ℤ) from rfl]
    cases j with
    | zero => exact iff_of_false (show ¬(false=true) by decide) (by omega)
    | succ j =>
      change (rep true q (rep false 1 (rep true 1 r)))[j]?.getD false=true ↔ _
      have z : ∀ k, r[k]?.getD false=false := hr
      simp [read_rep,z]
      omega

theorem blankView (i j : ℕ) : view (R (0 : Fin 17) (zero i []) (zero (j+1) []))=blank 0 := by
  refine Prod.ext rfl ?_
  funext k
  cases k with
  | negSucc n => exact allZero_zero i allZero_nil n
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n => exact allZero_zero j allZero_nil n

theorem boot : run table (blank 0) 69=some (pair 2 2) := by
  have g := iterate_sound bootZ
  rwa [blankView,viewPair (by decide : 1≤2) 2 allZero_nil allZero_nil] at g

theorem boundary (q : ℕ) : run table (pair 1 q) 2=none := by
  have z : (pair 1 q).2 0=false := by apply decide_eq_false;omega
  change (step table (pair 1 q)).bind (step table)=none
  unfold step
  rw [z]
  simp [table,pair]

theorem merge (hp : p.Prime) (hq : q.Prime) :
    run table (pair p q) (mergeTime p q)=some (pair (p+q) 2) := by
  have h := iterate_sound (doubleZ hp hq [] [])
  have := hp.two_le
  rwa [viewPair (by omega : 1≤p) q allZero_nil (allZero_cons (allZero_cons allZero_nil)),
    viewPair (by omega : 1≤p+q) 2 allZero_nil allZero_nil] at h

theorem leftComposite (hp : 2≤p) (bad : ¬p.Prime) (q : ℕ) :
    run table (pair p q) (leftTime p)=some (pair (p-1) (q+1)) := by
  have h := iterate_sound (leftPairZ hp bad q [] [])
  rwa [viewPair (by omega : 1≤p) q allZero_nil allZero_nil,
    viewPair (by omega : 1≤p-1) (q+1) allZero_nil allZero_nil] at h

theorem rightComposite (hp : p.Prime) (hq : 2≤q) (bad : ¬q.Prime) :
    run table (pair p q) (rightTime p q)=some (carry (p-1) q) := by
  have h := iterate_sound (rightZ hp hq bad [] [])
  have := hp.two_le
  rwa [viewPair (by omega : 1≤p) q allZero_nil allZero_nil,
    viewCarry (by omega : 1≤p-1) q allZero_nil allZero_nil] at h

theorem wrongAtReturn (hp : p.Prime) (hq : 2≤q) (bad : ¬q.Prime) :
    run table (pair p q) (rightTime p q)≠some (pair (p-1) (q+1)) := by
  rw [rightComposite hp hq bad]
  intro h
  have a : (carry (p-1) q).2 ((q:ℤ)+1)=false := by apply decide_eq_false;omega
  have b : (pair (p-1) (q+1)).2 ((q:ℤ)+1)=true := by apply decide_eq_true;omega
  rw [Option.some.inj h,b] at a
  contradiction

end TM17.Long
#print axioms TM17.Long.viewPair
#print axioms TM17.Long.viewCarry
#print axioms TM17.Long.boot
#print axioms TM17.Long.boundary
#print axioms TM17.Long.merge
#print axioms TM17.Long.leftComposite
#print axioms TM17.Long.rightComposite
#print axioms TM17.Long.wrongAtReturn
