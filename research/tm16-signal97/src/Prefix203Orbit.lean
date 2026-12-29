import Prefix203

/-! Exact drift implies that even with the head as origin, no full
configuration ever repeats on any of the eight drifting trajectories. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace TM17.Prefix203

def marker (i : Fin 24) : ℕ :=
  match i.val % 12 with
  | 0 => 6
  | 1 => 4
  | _ => 3

def rest (i : Fin 24) : Bits :=
  match i.val % 12 with
  | 0 => [false,true,true,true,true,false]
  | 1 => [false,false,true,false,true,false,false]
  | _ => [false,false,false,false,true,false,false,false]

theorem leftShape : ∀ i : Fin 24, zero 3 (debris i) = zero (marker i) (true::rest i) := by
  decide +kernel

theorem bit (i : Fin 24) (n d : ℕ) :
    (view (sweep (zero n (debris i)))).2 (.negSucc d) = true ↔
      n + marker i ≤ d ∧ (true::rest i)[d-(n+marker i)]?.getD false = true := by
  change (zero 3 (zero n (debris i)))[d]?.getD false = true ↔ _
  have hs := leftShape i
  unfold zero at hs ⊢
  rw [rep_add, Nat.add_comm 3 n, ← rep_add, hs, rep_add, read_rep]
  simp

theorem different (i : Fin 24) {n m : ℕ} (lt : n < m) :
    view (sweep (zero n (debris i))) ≠ view (sweep (zero m (debris i))) := by
  intro h
  have witness := (bit i n (n + marker i)).mpr ⟨le_rfl,by simp⟩
  rw [h,bit] at witness
  omega

theorem period {M : Machine 16} {s : Fin 16} {t d : ℕ}
    (h : run M (blank s) t = run M (blank s) (t+d)) {u : ℕ} (le : t ≤ u) (k : ℕ) :
    run M (blank s) u = run M (blank s) (u+k*d) := by
  induction k with
  | zero => rw [Nat.zero_mul,Nat.add_zero]
  | succ k ih =>
    refine ih.trans ?_
    have e := congrArg (fun c : Option (Config 16) => c.bind (fun x => run M x (u+k*d-t))) h
    change (run M (blank s) t).bind _ = (run M (blank s) (t+d)).bind _ at e
    rw [←run_add,←run_add] at e
    rw [show t+(u+k*d-t)=u+k*d by omega,
        show t+d+(u+k*d-t)=u+(k+1)*d by rw [Nat.succ_mul]; omega] at e
    exact e

theorem neverRepeats {i : Fin 24} (no : stopTime i = none) {t u : ℕ} (lt : t < u) :
    run (machine i) (blank 6) t ≠ run (machine i) (blank 6) u := by
  intro eq
  let d := u - t
  have h : run (machine i) (blank 6) t = run (machine i) (blank 6) (t+d) := by
    rwa [show t + d = u by unfold d; omega]
  have h' := period h (u := onset i + 7*t) (by omega) 7
  rw [Nat.add_assoc,← Nat.mul_add,drift no,drift no, Option.some.injEq] at h'
  exact different i (n:=t) (m:=t+d) (by unfold d; omega) h'

end TM17.Prefix203
#print axioms TM17.Prefix203.neverRepeats
