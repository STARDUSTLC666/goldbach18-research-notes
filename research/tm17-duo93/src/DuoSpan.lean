import DuoRow
/-! A block certificate records each complete row and every restart.
The last row is followed by a prime short input. -/
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 5000000
namespace TM17.Duo

def pad (d : ℕ) := zero (2*d) []
def finalTape (p : ℕ) := entry 1 (stack p []) []

inductive Certificate : ℕ → ℕ → Prop
  | last {n : ℕ} (gold : Gold n) (stop : (n+1).Prime) : Certificate n 1
  | next {n d : ℕ} (gold : Gold n) (live : ¬(n+1).Prime)
      (rest : Certificate (n+2) d) : Certificate n (d+1)

inductive Blocks : ℕ → ℕ → Prop
  | last {n : ℕ} (row : Run1 table (base n (pad 1)) (link n []))
      (finish : Run table (link n []) (finalTape (n+1))) : Blocks n 1
  | next {n d : ℕ} (row : Run1 table (base n (pad (d+1))) (link n (pad d)))
      (resume : Run table (link n (pad d)) (base (n+2) (pad d)))
      (rest : Blocks (n+2) d) : Blocks n (d+1)

variable {n d : ℕ}
theorem verify (cert : Certificate n d) (hn : 6≤n) (even : 2∣n) : Blocks n d := by
  induction cert with
  | @last n g ok =>
    exact .last (nextRow hn even g []) (Run.ofGo (toRight ok (by decide : 1≤1) [] []))
  | @next n d g live _ ih =>
    have eq : pad (d+1)=more (pad d) := by unfold pad; rw [Nat.mul_succ];rfl
    exact .next (by rw [eq];exact nextRow hn even g _) (passLink hn live _)
      (ih (by omega) (by omega))

theorem finish (series : Blocks n d) :
    Run1 table (base n (pad d)) (finalTape (n+2*d-1)) := by
  induction series with
  | @last n row halt =>
    rw [show n+2*1-1=n+1 by omega]
    exact row.trans_run halt
  | @next n d row resume _ ih =>
    rw [show n+2*(d+1)-1=n+2+2*d-1 by omega]
    exact row.trans_run (resume.trans ih.run)

theorem seededSeries (cert : Certificate n d) (hn : 6≤n) (even : 2∣n) :
    Blocks n d ∧ reaches table (seed n) (view (finalTape (n+2*d-1))) := by
  have b := verify cert hn even
  exact ⟨b,(show reaches table (seed n) (view (base n (pad d))) from
    ⟨_,by omega,start hn (2*d)⟩).trans (finish b).reaches⟩

end TM17.Duo
#print axioms TM17.Duo.seededSeries
