import SharedLeft
/-! A forced seven-step entrance into the closed region, independent of
all four choices of the reverse controller. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace TM17.Bridge
open Relay.Boundary (Safe)
open SharedLeft (bridge coreRun noGate noTrial)

def Locked (m : Machine 17) (x : Config 17) : Prop :=
  ∀ t : ℕ, ∃ y, run m x t=some y ∧ (0<t → y.1≠3) ∧
    ∀ e k l r, y ≠ view (trial e k l r)

theorem singleBand (n : ℕ) (r : Bits) :
    Safe (view (R (k:=17) 1 (zero (n+1) [true]) (true::r))) := by
  apply Safe.b
  · let x := (view (R (k:=17) 1 (zero (n+1) [true]) (true::r))).2
    have atMark {i : ℤ} (lt : i≤ -1) (h : x i=true) : i=Int.negSucc (n+1) := by
      cases i with
      | ofNat m => change (m:ℤ)≤ -1 at lt;omega
      | negSucc m =>
        change (rep false (n+1) [true])[m]?.getD false=true at h
        have endRead (j : ℕ) : [true][j]?.getD false=true ↔ j=0 := by cases j <;> simp
        simp only [read_rep,endRead,Bool.false_eq_true,and_false,false_or] at h
        omega
    intro i j k ij jk hi u v
    have := atMark (by omega) u
    have := atMark hi v
    rw [show j=i by omega]
    exact u
  · exact Or.inr rfl

variable (c j u v : Hole)
local notation "M" => table (Slots.reverse c j u v)

private theorem lockAux (g b : ℕ) (r : Bits) :
    Locked M (view (R 3 (zero (g+4) [true]) (zero (b+2) (true::r)))) := by
  let x : Tape 17 := R 3 (zero (g+4) [true]) (zero (b+2) (true::r))
  let tail := false::false::true::true::zero b (true::r)
  let z : Tape 17 := R 1 (zero (g+1) [true]) (true::tail)
  have path : Go M 7 x z := rfl
  intro t
  by_cases after : 7≤t
  · obtain ⟨y,reach,s⟩ := coreRun (bridge _) (singleBand g tail) (t-7) (m:=M)
    refine ⟨y,?_,fun _ => noGate s,noTrial s⟩
    rw [show t=7+(t-7) by omega,run_add,iterate_sound path]
    exact reach
  have before : ∀ s : Fin 17, (0<t → s≠3) → s≠1 →
      (run M (view x) t).map Prod.fst=some s →
      ∃ y, run M (view x) t=some y ∧ (0<t → y.1≠3) ∧
        ∀ e k l r, y ≠ view (trial e k l r) := by
    intro s hs ns fst
    cases eq : run M (view x) t with
    | none => rw [eq] at fst;contradiction
    | some y =>
      rw [eq] at fst
      have id : y.1=s := Option.some.inj fst
      refine ⟨y,rfl,by rw [id];exact hs,?_⟩
      intro e k l r hy
      rw [hy] at id
      exact ns id.symm
  change ∃ y, run M (view x) t=some y ∧ _
  have cases_t : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨ t=6 := by omega
  rcases cases_t with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact before 3 (by decide) (by decide) rfl
  · exact before 2 (by decide) (by decide) rfl
  · exact before 4 (by decide) (by decide) rfl
  · exact before 9 (by decide) (by decide) rfl
  · exact before 14 (by decide) (by decide) rfl
  · exact before 2 (by decide) (by decide) rfl
  · exact before 4 (by decide) (by decide) rfl

theorem reverseLock {n a : ℕ} (ha : 2≤a) (hn : a+3≤n) (r : Bits) :
    Locked M (view (gate n a [] r)) := by
  have aux := lockAux c j u v (n-a-3) (a-2) r
  rw [show n-a-3+4=n-a+1 by omega,show a-2+2=a by omega] at aux
  exact aux

end TM17.Bridge
#print axioms TM17.Bridge.reverseLock
