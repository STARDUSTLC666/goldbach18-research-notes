import Fold17
/-! Macro endpoints, with the least failing row included. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace TM17.Fold
open GB18FixedTape
open Rows (Bad Has)

def Least (n : ℕ) := Bad n ∧ ∀ m : ℕ, Bad m → n≤m
def Before (n : ℕ) := ∀ m : ℕ, m<n → ¬Bad m

theorem leastOfExists (h : ∃ n, Bad n) : ∃ n, Least n := by
  obtain ⟨n,a⟩ := h
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases smaller : ∃ i < n, Bad i
    · obtain ⟨i,lt,b⟩ := smaller
      exact ih i lt b
    exact ⟨n,a,fun i b => Nat.le_of_not_gt (fun lt => smaller ⟨i,lt,b⟩)⟩

theorem hasIff (n : ℕ) : Has n ↔ HasPair n := by
  simp only [Has,HasPair,GB18Fixed.Relative.prime]

theorem atLeastSix {n : ℕ} (a : Bad n) : 6≤n := by
  obtain ⟨l,ev,h⟩ := (Rows.badIff n).mp a
  by_contra! small
  rw [show n=4 by omega] at h
  exact h ((hasIff 4).mpr Blank.four)

theorem advance {n : ℕ} (l : 6≤n) (ev : n%2=0) (ok : ¬Bad n) :
    reaches program (stage n) (stage (n+2)) := by
  rcases Blank.stageStep n l ev with ⟨_,t,pos,e⟩|⟨h,_⟩
  · exact ⟨t,pos,lift e⟩
  exact (ok ((Rows.badIff n).mpr ⟨by omega,ev,fun a => h ((hasIff n).mp a)⟩)).elim

theorem enters {n : ℕ} (l : 6≤n) (ev : n%2=0) (before : Before n) :
    ∃ t, trace t=some (stage n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases e : n=6
    · exact ⟨58,by rw [e];exact boot⟩
    obtain ⟨t,ht⟩ := ih (n-2) (by omega) (by omega) (by omega)
      (fun m a => before m (by omega))
    obtain ⟨u,_,hu⟩ := advance (n:=n-2) (by omega) (by omega) (before _ (by omega))
    rw [show n-2+2=n by omega] at hu
    refine ⟨t+u,?_⟩
    unfold trace at *
    rw [run_add,ht,Option.bind_some,hu]

theorem exhaust {p q : ℕ} (hp : 1 ≤ p) (ne : p ≠ 2) (hq : 3 ≤ q)
    (ev : (p+q)%2=0) (missing : ¬HasPair (p+q)) :
    ∃ t, run program (pair p q) t=some (pair 1 (p+q-1)) := by
  induction p using Nat.strong_induction_on generalizing q with
  | ind p ih =>
    by_cases last : p=1
    · subst p
      rw [show 1+q-1=q by omega]
      exact ⟨0,rfl⟩
    rcases Blank.testPair p q (by omega) hq with ⟨a,b,_⟩|⟨_,i,lo,nei,lt,_,t,h⟩
    · exact (missing ⟨p,q,a,b,rfl⟩).elim
    have e : i+(p+q-i)=p+q := by omega
    obtain ⟨u,g⟩ := ih i lt lo nei (q:=p+q-i) (by omega) (by omega) (by rwa [e])
    rw [e] at g
    refine ⟨t+u,?_⟩
    rw [run_add,lift h,Option.bind_some,g]

theorem report {n : ℕ} (h : Least n) : ∃ t, trace t=some (pair 1 (n-1)) := by
  have lo := atLeastSix h.1
  obtain ⟨_,even,miss⟩ := (Rows.badIff n).mp h.1
  obtain ⟨t,g⟩ := enters lo even (fun m lt b => Nat.not_le_of_lt lt (h.2 m b))
  have e : n-3+3=n := by omega
  have absent : ¬HasPair (n-3+3) := by rwa [e,←hasIff]
  obtain ⟨u,a⟩ := exhaust (p:=n-3) (q:=3) (by omega) (by omega) (by omega) (by omega) absent
  rw [e] at a
  refine ⟨t+u,?_⟩
  unfold trace at *
  rw [run_add,g,Option.bind_some]
  exact a

end TM17.Fold
#print axioms TM17.Fold.advance
#print axioms TM17.Fold.enters
#print axioms TM17.Fold.exhaust
#print axioms TM17.Fold.report

