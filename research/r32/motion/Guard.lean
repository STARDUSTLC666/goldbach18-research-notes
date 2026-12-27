import TickControl
/-! An actual path with no internal visit to a possible standard pair. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
namespace New18.Guard
open Tick (key blockCost scanned)
open Control
variable {x y z' : Conf} {u v : ℕ}
def Away (x : Conf) := x.s ≠ .O ∨ x.h=false ∨ x.l≠[]
def At (x y : Conf) (u : ℕ) :=
  run step x u = y ∧ ∀ i, 0<i → i<u → Away (run step x i)
lemma join (a : At x y u) (b : At y z' v) (m : Away y) : At x z' (u+v) := by
  refine ⟨by rw [run_add,a.1,b.1],?_⟩
  intro i hi l
  rcases lt_trichotomy i u with s|s|s
  · exact a.2 i hi s
  · rwa [s,a.1]
  rw [show i=u+(i-u) by omega,run_add,a.1]
  exact b.2 _ (by omega) (by omega)
lemma second_away (p q : ℕ) : Away (entry (ltape p) (z 2) q) := by
  exact .inr (.inr (by intro h;cases h))

theorem block_time (l r : Tape) (n : ℕ) (hn : 2≤n) :
    (n.Prime → At (entry l r n) (finish l r (n+1) 0) (blockCost n)) ∧
    (¬n.Prime → ∃ b, key n + b = n ∧
      At (entry l r n) (finish l r (key n) (b+1)) (blockCost n)) := by
  obtain ⟨d,a,b,c,v,e,h⟩ := scanned l r n 0 (n-1) (by omega) (by omega) (by intro k l u;omega)
  have f := ((initTrace l r n hn).next h).erase (by intro e;cases e)
  have u : At (entry l r n) (finish l r (key n) (d-1)) (blockCost n) := by
    unfold At blockCost
    rw [Nat.add_assoc,run_add]
    refine ⟨f.1,fun i pos lt => ?_⟩
    rw [show i=1+(i-1) by omega,run_add]
    exact .inl (f.2 _ (by omega))
  change key n+d=n+2 at e
  constructor
  · intro pr
    have eq := (pr.eq_one_or_self_of_dvd d c).resolve_right (by omega)
    rwa [show key n=n+1 by omega,show d-1=0 by omega] at u
  intro np
  have l : 2≤d := by
    by_contra no
    exact np (Nat.prime_def_lt'.mpr ⟨hn,fun k hk hkn => v k (by omega) hkn⟩)
  exact ⟨d-2,by omega,by rw [show d-2+1=d-1 by omega];exact u⟩
end New18.Guard
#print axioms New18.Guard.block_time
