import Confluence64
/-! Eventual confluence is equality of the sets of final output lengths.
All infinite runs from legal pair inputs share a common tail. The statements
are conditional on the machine rules and do not assume any infinite run. -/
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Goldbach18.Rule64
open Cross49 Rise56 Seed54 Patch60

variable {k p q a b n m i j L : ℕ} {M : Machine k} {o z : Fin k}
    {x y u : Config k}

def Outputs (M : Machine k) (z : Fin k) (x : Config k) : Set ℕ :=
  {l | ∃ n, run M x n=some (output z l)}

def Alive (M : Machine k) (x : Config k) := ∀ t, ∃ y, run M x t=some y

lemma copyOutput (v : Valid M o z) (r : run M x n=some u) (s : run M y m=some u)
    (h : L ∈ Outputs M z x) : L ∈ Outputs M z y := by
  obtain ⟨_,f⟩ := h
  obtain ⟨j,_,g⟩ := after (v.stops _) f r
  exact ⟨m+j, by rw [run_add,s];exact g⟩

theorem sameOutputs (v : Valid M o z) (h : Merge M x y) :
    Outputs M z x=Outputs M z y := by
  obtain ⟨_,_,_,r,s⟩ := h
  exact Set.ext fun _ => ⟨copyOutput v r s,copyOutput v s r⟩

theorem aliveIff (v : Valid M o z) (hp : 1≤p) (hq : 2≤q) :
    Alive M (pair o p q) ↔ Outputs M z (pair o p q)=∅ := by
  constructor
  · intro h
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro l ⟨t,f⟩
    obtain ⟨y,g⟩ := h (t+1)
    rw [run_add,f] at g
    change step M (output z l)=some y at g
    rw [v.stops l] at g
    contradiction
  intro empty t
  induction t with
  | zero => exact ⟨_,rfl⟩
  | succ t ih =>
    obtain ⟨x,r⟩ := ih
    cases e : step M x with
    | none =>
      obtain ⟨d,eq⟩ := finish v p q hp hq r e
      have bad : p+q+2*d ∈ Outputs M z (pair o p q) := ⟨t,by rwa [← eq]⟩
      rw [empty] at bad
      exact (Set.notMem_empty _ bad).elim
    | some y =>
      exact ⟨y,by rw [run_add,r];exact e⟩

theorem cofinal (v : Valid M o z) (hp : 1≤p) (hq : 2≤q)
    (h : Alive M (pair o p q)) (le : p+q≤L) (even : L%2=0) :
    ∃! t, run M (pair o p q) t=some (pair o L 2) := by
  have no (t d : ℕ) (r : run M (pair o p q) t=some (output z d)) : False := by
    have bad : d ∈ Outputs M z (pair o p q) := ⟨t,r⟩
    rw [(aliveIff v hp hq).mp h] at bad
    exact Set.notMem_empty _ bad
  have par : (p+q)%2=0 := by
    by_contra u
    obtain ⟨_,_,_,r⟩ := odd_closes v hp hq (by omega)
    exact no _ _ r
  rcases horizon v hp hq ((L-(p+q))/2) with ⟨_,_,_,_,r⟩|⟨t,_,r⟩
  · exact (no _ _ r).elim
  rw [show p+q+2*((L-(p+q))/2)=L by omega] at r
  exact ⟨t,r,fun _ f => unique_time v hp hq f r⟩

theorem infiniteMeet (v : Valid M o z) (hp : 1≤p) (hq : 2≤q) (ha : 1≤a) (hb : 2≤b)
    (h : Alive M (pair o p q)) (g : Alive M (pair o a b)) :
    Merge M (pair o p q) (pair o a b) := by
  let D := 2*(p+q+a+b)
  obtain ⟨i,r,_⟩ := cofinal (L:=D) v hp hq h (by unfold D;omega) (by unfold D;omega)
  obtain ⟨j,s,_⟩ := cofinal (L:=D) v ha hb g (by unfold D;omega) (by unfold D;omega)
  exact ⟨i,j,_,r,s⟩

theorem outcome (v : Valid M o z) (hp : 1≤p) (hq : 2≤q) (ha : 1≤a) (hb : 2≤b) :
    Merge M (pair o p q) (pair o a b) ↔
      Outputs M z (pair o p q)=Outputs M z (pair o a b) := by
  refine ⟨sameOutputs v,?_⟩
  intro eq
  by_cases h : Outputs M z (pair o p q)=∅
  · exact infiniteMeet v hp hq ha hb ((aliveIff v hp hq).mpr h)
      ((aliveIff v ha hb).mpr (eq.symm.trans h))
  obtain ⟨L,u⟩ := Set.nonempty_iff_ne_empty.mpr h
  have g : L ∈ Outputs M z (pair o a b) := by rwa [←eq]
  obtain ⟨i,r⟩ := u
  obtain ⟨j,s⟩ := g
  exact ⟨i,j,_,r,s⟩

theorem commonTail (v : Valid M o z) (hp : 1≤p) (hq : 2≤q) (ha : 1≤a) (hb : 2≤b)
    (h : Alive M (pair o p q)) (g : Alive M (pair o a b)) :
    ∃ n m, (∀ t, ∃ x, run M (pair o p q) (n+t)=some x ∧
      run M (pair o a b) (m+t)=some x) ∧
      ∀ i j y, run M (pair o p q) i=some y → run M (pair o a b) j=some y → n+j=i+m := by
  obtain ⟨n,m,u,r,s⟩ := infiniteMeet v hp hq ha hb h g
  refine ⟨n,m,?_,fun _ _ _ r' s' => lag v ha hb r s r' s'⟩
  intro t
  obtain ⟨x,f⟩ := h (n+t)
  refine ⟨x,f,?_⟩
  rw [run_add,r] at f
  rw [run_add,s]
  exact f

theorem sameResult (v : Valid M o z) (hp : 1≤p) (hq : 2≤q) (ha : 1≤a) (hb : 2≤b) :
    Outputs M z (pair o p q)=Outputs M z (pair o a b) ↔ compatible p q a b=true :=
  (outcome v hp hq ha hb).symm.trans (classify v hp hq ha hb)

end Goldbach18.Rule64
#print axioms Goldbach18.Rule64.copyOutput
#print axioms Goldbach18.Rule64.sameOutputs
#print axioms Goldbach18.Rule64.aliveIff
#print axioms Goldbach18.Rule64.cofinal
#print axioms Goldbach18.Rule64.infiniteMeet
#print axioms Goldbach18.Rule64.outcome
#print axioms Goldbach18.Rule64.commonTail
#print axioms Goldbach18.Rule64.sameResult
