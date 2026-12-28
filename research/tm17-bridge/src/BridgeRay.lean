import BridgeStep
import FarMarker
/-! Geometry of the two canonical endpoints of the composite-left return
immediately after the (p,3) reset. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace TM17.Bridge

def launch (p : ℕ) := gate (p+3) 1 [] (zero 3 [true,true])
def retryOdd (p d : ℕ) := trial (d-1) (p+1-d) [] (zero 4 [true,true])

variable {p d : ℕ}

private theorem readSingle (m i : ℕ) :
    (zero m [true])[i]?.getD false=true ↔ i=m := by
  unfold zero
  rw [read_rep]
  have aux (j : ℕ) : ([true][j]?.getD false=true) ↔ j=0 := by
    cases j <;> simp
  rw [aux]
  simp only [Bool.false_eq_true,and_false,false_or]
  omega

theorem launchRead (p i : ℕ) :
    (view (launch p)).2 (.negSucc i)=true ↔ i=p+3 :=
  readSingle (p+3) i

theorem retryRead (lo : 1≤d) (hi : d≤p+1) (i : ℕ) :
    (view (retryOdd p d)).2 (.negSucc i)=true ↔ i=p+3 ∨ i=d := by
  change (zero (d-1+1) (true::zero (p+1-d+1) [true]))[i]?.getD false=true ↔ _
  rw [show d-1+1=d by omega]
  have aux (j : ℕ) :
      (true::zero (p+1-d+1) [true])[j]?.getD false=true ↔ j=0 ∨ j=p+1-d+2 := by
    cases j with
    | zero => simp
    | succ j =>
      rw [List.getElem?_cons_succ,readSingle]
      omega
  rw [show zero d=rep false d from rfl,read_rep,aux]
  simp only [Bool.false_eq_true,and_false,false_or]
  omega

private theorem edge {x : Config 17} (m : ℕ) (r : ℕ → Prop)
    (read : ∀ i, x.2 (.negSucc i)=true ↔ i=m ∨ r i)
    (limit : ∀ i, r i → i<m) : Far.Edge x (m+1) := by
  constructor
  · intro j lt
    cases j with
    | ofNat i => change (i:ℤ) < -((m+1:ℕ):ℤ) at lt;omega
    | negSucc i =>
      cases h : x.2 (.negSucc i) with
      | false => rfl
      | true =>
        rcases (read i).mp h with e|e
        · omega
        · have := limit i e
          omega
  · rw [show -((m+1:ℕ):ℤ)=Int.negSucc m by omega]
    exact (read m).mpr (Or.inl rfl)

private theorem extended {x y : Config 17} (m n : ℕ) (r : ℕ → Prop)
    (read : ∀ i, x.2 (.negSucc i)=true ↔ i=m ∨ r i)
    (next : ∀ i, y.2 (.negSucc i)=true ↔ i=m+n ∨ r i)
    (limit : ∀ i, r i → i<m) (state : x.1=y.1)
    (rest : ∀ j : ℕ, x.2 (.ofNat j)=y.2 (.ofNat j)) :
    Far.elongate x (m+1) n=y := by
  apply Prod.ext
  · exact state
  funext j
  cases j with
  | ofNat i =>
    unfold Far.elongate
    dsimp only
    rw [ite_eq_left (show -((m+1:ℕ):ℤ)<Int.ofNat i by change -((m+1:ℕ):ℤ)<(i:ℤ);omega)]
    exact rest _
  | negSucc i =>
    apply Bool.eq_iff_iff.mpr
    simp only [Far.elongate,next]
    split
    · rw [read]
      by_cases hr : r i <;> simp only [hr,or_true,or_false];omega
    · rw [decide_eq_true_eq]
      have h : ¬r i := fun h => by have := limit i h;omega
      rw [or_iff_left h]
      omega

theorem pump {M : Machine 17} {t : ℕ}
    (lo : 1≤d) (hi : d≤p+1)
    (h : run M (view (launch p)) t=some (view (retryOdd p d)))
    (short : t < 2*p+8) (n : ℕ) :
    run M (view (launch (p+n))) t=some (view (retryOdd (p+n) d)) := by
  have r1 (i : ℕ) : (view (launch p)).2 (.negSucc i)=true ↔ i=p+3 ∨ False := by
    rw [launchRead,or_false]
  have r2 (i : ℕ) : (view (launch (p+n))).2 (.negSucc i)=true ↔ i=p+3+n ∨ False := by
    rw [launchRead,or_false];omega
  have r3 (i : ℕ) : (view (retryOdd (p+n) d)).2 (.negSucc i)=true ↔ i=p+3+n ∨ i=d := by
    rw [retryRead lo (by omega)];omega
  have a := edge (p+3) (fun _ => False) r1 (by simp)
  have b := edge (p+3) (fun i => i=d) (retryRead lo hi) (by intros;omega)
  have g := Far.stretch h a b (by omega) n
  rw [extended _ _ (fun _ => False) r1 r2 (by simp) rfl (by intro j;cases j <;> rfl),
    extended _ _ (fun i => i=d) (retryRead lo hi) r3 (by intros;omega) rfl
      (by intro j;cases j <;> rfl)] at g
  exact g

end TM17.Bridge
#print axioms TM17.Bridge.pump
