import Phase64
/-! If a long first block fits an intermediate local pattern, then the
entire variable second block is still outside that pattern. Substituting
a suitable length forces termination, contradicting suffix independence. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 7000
namespace Goldbach18.Drift64
open Patch60 Cross49 Rise56

variable {r p q : ℕ} {M : Machine r} {o z : Fin r} {d : Bool}
  {x : Tape 18} {e : Fin 18 → Fin r} {u : Bits}

lemma extendRight (hit : lift e (view (attach d x u))=pair o p q)
    (larger : x.right.length < p) (c : ℕ) :
    ∃ w, lift e (view (attach d x w))=pair o p c := by
  have fixed := congrArg Prod.fst hit
  have cells (i : ℤ) := congrArg (fun a : Config r => a.2 i) hit
  cases d
  · let y := pairTape o p c [] []
    refine ⟨y.right.drop x.right.length,Prod.ext fixed ?_⟩
    funext i
    cases i with
    | negSucc i =>
      have h := cells (Int.negSucc i)
      change x.left[i]?.getD false = (pair o p q).2 (Int.negSucc i) at h
      change x.left[i]?.getD false = (pair o p c).2 (Int.negSucc i)
      rw [h]
      simp only [pair,decide_eq_decide]
      omega
    | ofNat i =>
      cases i with
      | zero =>
        have h := cells 0
        change x.here = (pair o p q).2 0 at h
        change x.here = (pair o p c).2 0
        rw [h]
        simp [pair]
      | succ i =>
        change (x.right ++ y.right.drop x.right.length)[i]?.getD false =
          (pair o p c).2 (i.succ : ℤ)
        rcases lt_or_ge i x.right.length with a|a
        · have h := cells (i.succ : ℤ)
          change (x.right ++ u)[i]?.getD false = (pair o p q).2 (i.succ : ℤ) at h
          rw [List.getElem?_append_left a] at h ⊢
          rw [h]
          simp only [pair,decide_eq_decide]
          omega
        rw [List.getElem?_append_right a,List.getElem?_drop,Nat.add_sub_of_le a]
        have hy : view y=pair o p c := view_pairTape allZero_nil allZero_nil
        exact congrArg (fun b : Config r => b.2 (i.succ : ℤ)) hy
  have h := cells (x.right.length.succ : ℤ)
  change x.right[x.right.length]?.getD false =
    (pair o p q).2 (x.right.length.succ : ℤ) at h
  rw [List.getElem?_eq_none le_rfl] at h
  have j : (pair o p q).2 (x.right.length.succ : ℤ)=true := by
    apply decide_eq_true
    omega
  exact False.elim (Bool.false_ne_true (h.trans j))

theorem not_odd (v : Valid M o z) (hp : 1 ≤ p) (hq : 2 ≤ q)
    (odd : (p+q)%2=1) (g : Never M (pair o p q)) : False := by
  obtain ⟨t,l,_,halt⟩ := odd_closes v hp hq odd
  obtain ⟨a,reach⟩ := g (t+1)
  obtain ⟨m,_,_⟩ := after (v.stops _) halt reach
  omega

theorem incompatible (v : Valid M o z)
    (hit : lift e (view (attach d x u))=pair o p q) (larger : x.right.length < p)
    (invariant : ∀ w, Never M (lift e (view (attach d x w)))) : False := by
  let c := if p%2=0 then 3 else 2
  obtain ⟨w,g⟩ := extendRight hit larger c
  apply not_odd v (p:=p) (q:=c) (by omega) (by unfold c;split <;> omega)
    (by unfold c;split <;> omega)
  rw [←g]
  exact invariant w

end Goldbach18.Drift64
#print axioms Goldbach18.Drift64.extendRight
#print axioms Goldbach18.Drift64.incompatible
