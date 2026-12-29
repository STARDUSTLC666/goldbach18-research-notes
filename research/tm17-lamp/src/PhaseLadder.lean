import PhaseWalk
import Mathlib.Data.Nat.Find
/-! Fully conditional search from (3,3), with an explicit time bound. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace TM17.Phase
variable {f : Free}

def seed := view (point 3 3 [] [])
def stops (v : Free) (t : ℕ) :=
  ∃ z, run (table v) seed t=some z ∧ step (table v) z=none
def Bad (n : ℕ) := 4≤n ∧ 2∣n ∧ ¬Has n

theorem seed_pad (k : ℕ) : seed = view (point 3 3 [] (zero k [])) := by
  apply Prod.ext
  · rfl
  funext i
  cases i with
  | negSucc => rfl
  | ofNat j =>
    rcases j with _|_|_|_|_|_|j <;> first | rfl | exact (allZero_zero k allZero_nil j).symm

theorem chain (left : LeftReturn f) (right : RightReturn f) (i : ℕ)
    (yes : ∀ j<i, Has (6+2*j)) :
    ∀ r, ∃ t, i≤t ∧ Go (table f) t (point 3 3 [] (zero (2*i) r)) (point (3+2*i) 3 [] r) := by
  induction i with
  | zero => exact fun _ => ⟨0,by omega,Go.refl _ _⟩
  | succ i ih =>
    intro r
    obtain ⟨t,h,g⟩ := ih (fun j u => yes j (by omega)) (false::false::r)
    obtain ⟨s,k,d⟩ := rowOK left right (show 6≤6+2*i by omega) (by omega)
      (yes i (by omega)) [] r
    rw [show 6+2*i-3=3+2*i by omega,show 6+2*i-1=3+2*(i+1) by omega] at d
    unfold zero at g
    rw [rep_push,rep_push,show 2*i+1+1=2*(i+1) by omega] at g
    exact ⟨t+s,by omega,g.plus d⟩

theorem limit (left : LeftReturn f) (right : RightReturn f) {t : ℕ} (stop : stops f t) :
    ∃ n, Bad n ∧ n≤2*t+4 := by
  by_contra missing
  have yes (j : ℕ) (lt : j<t) : Has (6+2*j) := by
    by_contra h
    exact missing ⟨6+2*j,⟨by omega,by omega,h⟩,by omega⟩
  obtain ⟨u,le,g⟩ := chain left right t yes []
  obtain ⟨z,v,w⟩ := stop
  rw [seed_pad (2*t)] at v
  have h := iterate_sound g
  by_cases eq : t=u
  · subst u
    have a := Option.some.inj (v.symm.trans h)
    subst z
    have go : step (table f) (view (point (3+2*t) 3 [] [])) ≠ none := by
      unfold step
      simp [view,point,trial,R,table]
    exact go w
  obtain ⟨d,e⟩ : ∃ d,u=t+1+d := ⟨u-(t+1),by omega⟩
  have cut : run (table f) (view (point 3 3 [] (zero (2*t) []))) (t+1)=none := by
    change (run _ _ t).bind _=_
    rw [v,Option.bind_some,w]
  rw [e,run_add,cut] at h
  contradiction

theorem iffBad (left : LeftReturn f) (right : RightReturn f) :
    (∃ t, stops f t) ↔ ∃ n, Bad n := by
  classical
  constructor
  · rintro ⟨t,s⟩
    obtain ⟨n,h,_⟩ := limit left right s
    exact ⟨n,h⟩
  rintro ⟨n,lo,ev,bad⟩
  have big : 6≤n := by
    by_contra! h
    exact bad ⟨2,2,Nat.prime_two,Nat.prime_two,by omega⟩
  have miss : ∃ i, ¬Has (6+2*i) := ⟨(n-6)/2, by rw [show 6+2*((n-6)/2)=n by omega];exact bad⟩
  let i := Nat.find miss
  have yes : ∀ j<i, Has (6+2*j) := fun j h => Classical.byContradiction (Nat.find_min miss h)
  obtain ⟨t,_,g⟩ := chain left right i yes []
  obtain ⟨u,z,_,d,h,_,_⟩ := rowBad left right (show 6≤6+2*i by omega) (Nat.find_spec miss) [] []
  rw [show 6+2*i-3=3+2*i by omega] at d
  refine ⟨t+u,z,?_,h⟩
  rw [seed_pad (2*i),run_add,iterate_sound g,Option.bind_some,d]

end TM17.Phase
#print axioms TM17.Phase.limit
#print axioms TM17.Phase.iffBad

namespace TM17.Phase
variable {f : Free}
def fromBlank (v : Free) (s : Fin 17) (t : ℕ) :=
  ∃ z, run (table v) (blank s) t=some z ∧ step (table v) z=none

theorem transfer (left : LeftReturn f) (right : RightReturn f) (s : Fin 17) (k : ℕ)
    (init : run (table f) (blank s) k=some seed) :
    ((∃ t, fromBlank f s t) ↔ ∃ n, Bad n) ∧
    (∀ t, fromBlank f s t → ∃ n, Bad n ∧ n≤2*t+4) := by
  have sound (t : ℕ) (h : fromBlank f s t) : ∃ n, Bad n ∧ n≤2*t+4 := by
    obtain ⟨z,v,w⟩ := h
    have le : k≤t := by
      by_contra! lt
      have cut : run (table f) (blank s) (t+1)=none := by
        change (run _ _ t).bind _=_
        rw [v,Option.bind_some,w]
      rw [show k=t+1+(k-(t+1)) by omega,run_add,cut] at init
      contradiction
    rw [show t=k+(t-k) by omega,run_add,init,Option.bind_some] at v
    obtain ⟨n,u,b⟩ := limit left right (t:=t-k) ⟨z,v,w⟩
    exact ⟨n,u,by omega⟩
  refine ⟨⟨?_,?_⟩,sound⟩
  · rintro ⟨t,h⟩
    obtain ⟨n,u,_⟩ := sound t h
    exact ⟨n,u⟩
  · intro h
    obtain ⟨t,z,v,w⟩ := (iffBad left right).mpr h
    refine ⟨k+t,z,?_,w⟩
    rw [run_add,init,Option.bind_some,v]
end TM17.Phase
#print axioms TM17.Phase.transfer
