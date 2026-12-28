import DropBudget60
/-! The six moduli only control prime support. They need not be
periods for pumping. Selection is simultaneous for *all* inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 16000
namespace Goldbach18.Drop60
open Seed55 Cross49 Strip58 Port56 Drift59 Finset Powers58
variable {k c m p q b : ℕ} {M : Machine k} {o z : Fin k}

def six : List ℕ := [17,26,39,55,66,210]
def small : List ℕ := [7,6,10]

lemma options : ∀ T ∈ parts 17 17, (∀ p ∈ T, Nat.Prime p) →
    ∃ d ∈ six, ∀ p ∈ T, p ∣ d := by decide +kernel

lemma bySeven : ∀ T ∈ parts 7 7, (∀ p ∈ T, Nat.Prime p) →
    ∃ d ∈ small, ∀ p ∈ T, p ∣ d := by decide +kernel

def Guard (M : Machine k) (o : Fin k) (c D : ℕ) :=
  ∀ q, 2 ≤ q → Nat.Coprime q D → Mark M o q c

theorem select (v : Valid M o z) (room : Room M c) (size : 2 ≤ c)
    (h : cost (strides M) ≤ b) {ds : List ℕ}
    (L : ∀ T ∈ parts b b, (∀ p ∈ T, Nat.Prime p) → ∃ d ∈ ds, ∀ p ∈ T, p ∣ d) :
    ∃ d ∈ ds, Guard M o c d := by
  have sm : cost (primesOf M) ≤ b := (factorCost _).trans h
  have prime : ∀ p ∈ primesOf M, Nat.Prime p := by
    intro p hp
    obtain ⟨_,_,e⟩ := mem_biUnion.mp hp
    exact (Nat.mem_primeFactors.mp e).1
  have sub : primesOf M ⊆ Icc 1 b := by
    intro p hp
    exact mem_Icc.mpr ⟨(prime p hp).pos,
      (single_le_sum (f:=fun n => n) (fun _ _ => Nat.zero_le _) hp).trans sm⟩
  obtain ⟨d,hd,prop⟩ := L _ (listed sub sm) prime
  refine ⟨d,hd,?_⟩
  intro q hq cop
  by_contra dry
  obtain ⟨p,hp,dvd⟩ := excused room size v hq dry
  exact (prime _ hp).not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd dvd (prop p hp))

theorem guard18 {N : Machine 18} {i z : Fin 18} (v : Valid N i z) :
    ∃ d ∈ six, Guard N i 17 d :=
  select v (resource v).1 (by decide) (resource v).2 options

theorem guardPort {g : Plug} {z : Fin 18} (v : Valid (board g) 14 z) :
    ∃ d ∈ small, Guard (board g) 14 10 d :=
  select v (Probe.capacity g) (by decide) (seven (rules_progress v.updates)) bySeven

end Goldbach18.Drop60
#print axioms Goldbach18.Drop60.options
#print axioms Goldbach18.Drop60.select
#print axioms Goldbach18.Drop60.guard18
#print axioms Goldbach18.Drop60.guardPort
