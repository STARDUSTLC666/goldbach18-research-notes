import CutTime
import CutGreedy
/-! Consequences for the search interface. Only resets out of reachable
successful tests are constrained. Tape sizes and head motions are unrestricted. -/
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace TM17.Cut.Jump

theorem sorted {n : ℕ} {p q : ℕ → ℕ} (hp : ∀ i, (p i).Prime) (hq : ∀ i, (q i).Prime)
    (sum : ∀ i, p i + q i = n+2*i) (c t : ℕ) :
    (∃ i≥t, min (p i) (q i)+c+2 < min (p (i+1)) (q (i+1)) ∧
      max (p (i+1)) (q (i+1))+c < max (p i) (q i)) ∧
    (∃ i≥t, max (p i) (q i)+c+2 < max (p (i+1)) (q (i+1)) ∧
      min (p (i+1)) (q (i+1))+c < min (p i) (q i)) := by
  apply both (p:=fun i => max (p i) (q i)) (q:=fun i => min (p i) (q i)) (n:=n)
  · intro i
    rcases le_total (p i) (q i) with h|h
    · rw [max_eq_right h];exact hq i
    rw [max_eq_left h];exact hp i
  · intro i
    rcases le_total (p i) (q i) with h|h
    · rw [min_eq_left h];exact hp i
    rw [min_eq_right h];exact hq i
  intro i
  have := sum i
  omega

variable {k : ℕ} {m : Machine k} {C : Layout k} {s : Fin k}
variable {n p c i lo : ℕ} {x : Config k}

def atBlank (m : Machine k) (s : Fin k) (x : Config k) :=
  ∃ t, run m (blank s) t=some x

def success (m : Machine k) (C : Layout k) (s : Fin k) (n p : ℕ) (x : Config k) :=
  atBlank m s x ∧ C n p x ∧ 3≤p ∧ hit n p

theorem atBlank.later {d : ℕ} {y : Config k} (a : atBlank m s x)
    (h : run m x d=some y) : atBlank m s y := by
  obtain ⟨t,g⟩ := a
  exact ⟨t+d,by rw [run_add,g,Option.bind_some,h]⟩

theorem locate (L : Local m C) (hn : 6≤n) (he : 2∣n) (yes : hasPair n)
    (a : atBlank m s x) (shape : C n p x) (cut : covers n p) :
    ∃ q y, q≤p ∧ success m C s n q y := by
  induction p using Nat.strong_induction_on generalizing x with
  | ind p ih =>
    have h : 3≤p := by
      by_contra! small
      exact ended (by omega) (cut yes)
    by_cases ok : hit n p
    · exact ⟨p,x,le_rfl,a,shape,h,ok⟩
    obtain ⟨r,d,z,step,g,b⟩ := L.again hn he shape h ok
    obtain ⟨q,y,le,u⟩ := ih r (by omega) (a.later g) b (keeps cut ok step)
    exact ⟨q,y,by omega,u⟩

def next (m : Machine k) (C : Layout k) (n : ℕ) (x : Config k) (r : ℕ) :=
  ∃ d y, 0<d ∧ run m x d=some y ∧ C (n+2) r y ∧ covers (n+2) r

def Required (m : Machine k) (C : Layout k) (s : Fin k) (lo c i : ℕ) :=
  ∃ j<i, ∃ p x, success m C s (lo+2*j) p x ∧
    (∃ r, next m C (lo+2*j) x r) ∧
    ∀ r, next m C (lo+2*j) x r → p+c<r

theorem Valid.has (h : Valid n p) : hasPair n :=
  ⟨p,n-p,h.1,h.2,by have := h.le;omega⟩

theorem witnessed (block : FirstBlock lo c i) :
    ∀ j≤i, hasPair (lo+2*j) := by
  intro j le
  by_cases e : j=i
  · rw [e];exact block.2
  obtain ⟨q,v,_⟩ := (block.1 j).mpr (by omega)
  exact (v j le_rfl).has

theorem required (L : Local m C) (A : Start m C s lo) (block : FirstBlock lo c i) :
    Required m C s lo c i := by
  have low := A.size
  have even := A.even
  by_contra no
  have progress (j : ℕ) (le : j≤i) :
      ∃ p x, success m C s (lo+2*j) p x ∧ p≤best lo c j := by
    induction j with
    | zero =>
      obtain ⟨t,x,_,g,p,shape,cov⟩ := A.boot
      obtain ⟨r,y,_,hit⟩ := locate L low even (witnessed block 0 le)
        (show atBlank m s x from ⟨t,g⟩) shape cov
      obtain ⟨rp,pr,qr⟩ := hit.2.2.2
      exact ⟨r,y,hit,(largest_spec lo lo).2.2 r rp ⟨pr,qr⟩⟩
    | succ j ih =>
      obtain ⟨p,x,h,b⟩ := ih (by omega)
      obtain ⟨a,shape,size,ok⟩ := h
      have can : ∃ r, next m C (lo+2*j) x r := by
        obtain ⟨d,y,u,g,r,f,z⟩ := L.raise (by omega) (by omega) shape size ok
        exact ⟨r,d,y,u,g,f,z⟩
      have short : ∃ r, next m C (lo+2*j) x r ∧ r≤p+c := by
        by_contra! long
        exact no ⟨j,by omega,p,x,⟨a,shape,size,ok⟩,can,long⟩
      obtain ⟨r,⟨d,y,_,g,sh,cov⟩,le_r⟩ := short
      rw [show lo+2*j+2=lo+2*(j+1) by omega] at sh cov
      obtain ⟨q,z,le_q,hit⟩ := locate L (by omega) (by omega) (witnessed block _ le)
        (a.later g) sh cov
      refine ⟨q,z,hit,?_⟩
      rw [best,ite_eq_right (show best lo c j ≠ 0 by omega)]
      exact (largest_spec _ _).2.2 q (by omega) hit.2.2.2.2
  obtain ⟨p,x,h,b⟩ := progress i le_rfl
  have size := h.2.2.1
  have pos : best lo c i ≠ 0 := by omega
  exact (Nat.lt_irrefl i) ((block.1 i).mp (feasible_iff.mpr pos))

end TM17.Cut.Jump
#print axioms TM17.Cut.Jump.sorted
#print axioms TM17.Cut.Jump.locate
#print axioms TM17.Cut.Jump.witnessed
#print axioms TM17.Cut.Jump.required
