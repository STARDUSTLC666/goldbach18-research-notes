import DenseSquare
/-! Successful prefixes contain runs of any desired length at the
sweeping instruction C1. Their last step is followed by C0. Compare
observations only inside the causal cone of the initial tape. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace TM17.Dense.Queue

def observe (x : Config 17) := (x.1,x.2 0)
def seen (x : Config 17) (t : ℕ) := (run machine x t).map observe

variable {k n t j : ℕ}

theorem localRead {x y : Config 17} (hs : x.1=y.1)
    (eq : ∀ i : ℤ, -(t:ℤ)≤i → i≤t → x.2 i=y.2 i) :
    seen x t=seen y t := by
  unfold seen
  induction t generalizing x y with
  | zero =>
    change some (x.1,x.2 0) = some (y.1,y.2 0)
    rw [hs,eq 0 (by omega) (by omega)]
  | succ t ih =>
    rw [Nat.add_comm t 1,run_add,run_add machine y]
    change ((step machine x).bind _).map _=((step machine y).bind _).map _
    rw [stepView,stepView,hs,eq 0 (by omega) (by omega)]
    cases act machine y.1 (y.2 0) with
    | none => rfl
    | some a =>
      exact ih (x:=update x a) (y:=update y a) rfl (by
        intro i lo hi
        dsimp only [update]
        split
        · rw [eq (i+1) (by omega) (by omega)]
        · rw [eq (i + -1) (by omega) (by omega)])

theorem sweeping (hn : 4≤n) (le : j≤n-2) (l r : Bits) :
    seen (view (gate l (block n r))) (3+j)=some (2,decide (j<n-2)) := by
  obtain ⟨k,rfl⟩ : ∃ k,n=k+4 := ⟨n-4,by omega⟩
  let x := true::true::false::false::l
  let y := false::true::true::false::false::r
  have start : Go machine 3 (gate l (block (k+4) r)) (R 2 x (one (k+2) y)) := rfl
  have scan := Go.sweepR (show act machine 2 true=some (false,true,2) from rfl)
    j x (one (k+2-j) y)
  unfold one at scan
  rw [rep_add,show j+(k+2-j)=k+2 by omega] at scan
  unfold seen
  rw [iterate_sound (start.plus scan)]
  by_cases eq : j=k+2
  · rw [show k+2-j=0 by omega,decide_eq_false (by omega : ¬j<k+4-2)]
    rfl
  rw [show k+2-j=k+2-j-1+1 by omega,decide_eq_true (by omega : j<k+4-2)]
  rfl

def startSweep (k : ℕ) := 3+elapsed 4 k+3

theorem wide (ok : Good 4 k) (le : j≤4+2*k-2) :
    seen stream (startSweep k+j)=some (2,decide (j<4+2*k-2)) := by
  let n := 4+2*k
  let t := startSweep k+j
  have matchCells : seen stream t=seen (view (init t (record 4 (k+(t+1)) []))) t :=
    localRead rfl (fun i lo hi => sameCells t (k+(t+1)) [] i lo (by omega))
  rw [matchCells,recordAdd]
  obtain ⟨m,g⟩ := prefixPath ok t
  have e : t=3+elapsed 4 k+(3+j) := by unfold t startSweep;omega
  unfold seen
  rw [e] at g
  rw [e,run_add,iterate_sound (g _)]
  exact sweeping (by omega : 4≤n) le m (record (n+2) (3+elapsed 4 k+(3+j)) [])

end TM17.Dense.Queue
#print axioms TM17.Dense.Queue.localRead
#print axioms TM17.Dense.Queue.wide
