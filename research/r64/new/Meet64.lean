import Check62
/-! A meeting forces both executions to lie on the same schedule whenever
the earlier input is obliged to visit the later one. Even rows need not halt. -/
set_option autoImplicit false
set_option maxHeartbeats 4600000
namespace Goldbach18.Rule64
open Cross49 Rise56 Seed54 Patch60 Change62
variable {k p q a b n m j : ℕ} {M : Machine k} {o z : Fin k} {x : Config k}

theorem sync (v : Valid M o z) (hp : 1≤p) (hq : 2≤q)
    (r : run M (pair o p q) n=some x) (s : run M (pair o a b) m=some x)
    (y : run M (pair o p q) j=some (pair o a b)) : n=j+m := by
  apply unique_time v hp hq r
  rw [run_add,y]
  exact s

theorem rowHead (v : Valid M o z) (hp : 1≤p) (hq : 2≤q) (ha : 1≤a) (hb : 2≤b)
    (r : run M (pair o p q) n=some x) (s : run M (pair o a b) m=some x)
    (h : a+b = p+q+2*(j+1)) : reaches M (pair o p q) (pair o (a+b-2) 2) := by
  rcases horizon v hp hq j with ⟨u,w,t,_,g⟩|y
  · obtain ⟨i,_,f⟩ := after (v.stops _) g r
    have e : run M (pair o a b) (m+i)=some (output z (p+q+2*u)) := by
      rw [run_add,s]
      exact f
    obtain ⟨_,eq⟩ := finish v _ _ ha hb e (v.stops _)
    have := Unit51.length_eq eq
    omega
  rwa [show a+b-2=p+q+2*j by omega]

def Gap (r s a : ℕ) : Prop :=
  ∀ i ∈ List.range (r-a), ¬((r-i).Prime ∧ (s+i).Prime)

instance (r s a : ℕ) : Decidable (Gap r s a) := by unfold Gap; infer_instance

def Through (p q a b : ℕ) : Prop :=
  (p+q=a+b ∧ a<p ∧ Gap p q a) ∨
  (p+q<a+b ∧ (a+b-(p+q))%2=0 ∧ Gap (a+b-2) 2 a)
instance (p q a b : ℕ) : Decidable (Through p q a b) := by
  unfold Through; infer_instance

lemma descends (v : Valid M o z) (hq : 2≤q) (ha : 1≤a) (h : a≤p)
    (e : p+q=a+b) (u : Gap p q a) :
    ∃ t, (2*a+2)*(p-a) ≤ t ∧ run M (pair o p q) t=some (pair o a b) := by
  obtain ⟨t,m,g⟩ := delay (B:=p-a) (W:=2*a+2) v (by omega) hq
    (fun i l => u i (List.mem_range.mpr l)) (by omega)
  rw [show p-(p-a)=a by omega,show q+(p-a)=b by omega] at g
  exact ⟨t,m,g⟩

theorem mandatory (v : Valid M o z) (hp : 1≤p) (hq : 2≤q) (ha : 1≤a) (hb : 2≤b)
    (r : run M (pair o p q) n=some x) (s : run M (pair o a b) m=some x)
    (c : Through p q a b) : reaches M (pair o p q) (pair o a b) := by
  rcases c with ⟨e,h,u⟩|⟨h,g,u⟩
  · obtain ⟨t,l,y⟩ := descends v hq ha h.le e u
    exact ⟨t,lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) l,y⟩
  obtain ⟨j,y⟩ : ∃ j, a+b=p+q+2*(j+1) := ⟨(a+b-(p+q))/2-1,by omega⟩
  obtain ⟨t,t0,f⟩ := rowHead v hp hq ha hb r s y
  obtain ⟨l,_,d⟩ := descends (p:=a+b-2) (q:=2) v le_rfl ha (by omega)
    (by omega : a+b-2+2=a+b) u
  exact ⟨t+l,by omega,by rw [run_add,f];exact d⟩

theorem forcedTime (v : Valid M o z) (hp : 1≤p) (hq : 2≤q) (ha : 1≤a) (hb : 2≤b)
    (r : run M (pair o p q) n=some x) (s : run M (pair o a b) m=some x)
    (c : Through p q a b) : m<n ∧ run M (pair o p q) (n-m)=some (pair o a b) := by
  obtain ⟨t,t0,f⟩ := mandatory v hp hq ha hb r s c
  have eq := sync v hp hq r s f
  exact ⟨by omega,by rwa [show n-m=t by omega]⟩

end Goldbach18.Rule64
#print axioms Goldbach18.Rule64.sync
#print axioms Goldbach18.Rule64.rowHead
#print axioms Goldbach18.Rule64.descends
#print axioms Goldbach18.Rule64.mandatory
#print axioms Goldbach18.Rule64.forcedTime
