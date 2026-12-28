import Counter66
/-! No instruction outside the 9- or 12-instruction partial table is
used. The conclusion is preserved under arbitrary state maps. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 14000
namespace Goldbach18.Counter66
open Cross49 Patch60 Masks61 Change62

def start (d : Bool) := if d then 19 else 15
def cleared (d : Bool) := if d then 0 else 4
def suffix (d : Bool) : Bits := if d then [false,true,true,true,false,false,true,true,true]
  else [true,true]

theorem entrance (d : Bool) :
    run (core d) (pair 14 3 2) (start d)=some (view (frame d (cleared d) false [] (suffix d))) := by
  have t : snap (core d) 14 3 2 (start d)=
      some (canonical (frame d (cleared d) false [] (suffix d))) := by
    cases d <;> decide +kernel
  rw [←view_trim]
  exact correct t

theorem unbounded (d : Bool) (m : ℕ) :
    ∃ t n b l, m≤t ∧ run (core d) (pair 14 3 2) t=some (view (frame d n b l (suffix d))) := by
  induction m with
  | zero => exact ⟨_,_,_,_,Nat.zero_le _,entrance d⟩
  | succ m ih =>
    obtain ⟨t,n,b,l,h,hit⟩ := ih
    obtain ⟨u,k,c,a,pos,f⟩ := progress d n b l (suffix d)
    refine ⟨t+u,k,c,a,by omega,?_⟩
    rw [run_add,hit]
    exact iterate_sound f

theorem reject {k : ℕ} {d : Bool} {M : Machine k} {e : Fin 18 → Fin k} {z : Fin k}
    (h : Extends (core d) M e) : ¬Valid M (e 14) z := by
  intro v
  obtain ⟨t,l,_,halt⟩ := upper v (p:=3) (q:=2) (by decide) (by decide) (.inr rfl)
  obtain ⟨m,_,_,_,later,hit⟩ := unbounded d (t+1)
  obtain ⟨j,b,_⟩ := after (v.stops l) halt (h.run hit)
  omega

variable {w : Word} {s : Start} {z : Fin 18}

def pattern (d : Bool) : RMask64.Cube :=
  ⟨some 52, some (if d then 45 else 25), if d then some 25 else none, some 51, none⟩

theorem coveredCore (s : Start) (d : Bool) : Grow64.Contains (core d)
    (machine (partialWord (RMask64.fix s (pattern d)))) := by
  cases s <;> cases d <;> decide +kernel

/-- A necessary test common to all three templates, with R0 unconstrained. -/
theorem exclude (h : w ∈ space (plan s true true)) (g : w 12=52) (m : w 24=51)
    (a : w 20=25 ∨ (w 20=45 ∧ w 22=25)) : ¬Valid (machine w) 14 z := by
  have u : ∃ d, w ∈ space (RMask64.fix s (pattern d)) := by
    rcases a with t|⟨t,b⟩
    · refine ⟨false,?_⟩
      exact Cuts64.addPin (c:=some (24,51)) (Cuts64.addPin (c:=some (20,25))
        (Cuts64.addPin (c:=some (12,52)) h g) t) m
    refine ⟨true,?_⟩
    exact Cuts64.addPin (c:=some (24,51)) (Cuts64.addPin (c:=some (22,25))
      (Cuts64.addPin (c:=some (20,45)) (Cuts64.addPin (c:=some (12,52)) h g) t) b) m
  obtain ⟨d,t⟩ := u
  exact reject (z:=z) (e:=id) (Grow64.transfer (covered t) (coveredCore s d))

end Goldbach18.Counter66
#print axioms Goldbach18.Counter66.entrance
#print axioms Goldbach18.Counter66.unbounded
#print axioms Goldbach18.Counter66.reject
#print axioms Goldbach18.Counter66.coveredCore
#print axioms Goldbach18.Counter66.exclude
