import SeedParallel59
/-! Distinct prime streams have disjoint entire forward orbits.
Every equality here compares head-relative tapes, so it also excludes
translated collisions between different absolute head positions. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Goldbach18.Seed59
open Twin33 Seed54 Cross49 Rise56
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q a b n t u : ℕ}
  {x y : Config k} {i j : ℤ}

theorem distinct (v : Valid M o z) (hp : p.Prime) (ha : a.Prime)
    (g : run M (stream o p) n=some y) (h : run M (stream o a) t=some y) :
    p=a ∧ n=t := by
  obtain ⟨q,b,hq,hb,w⟩ := common g h
  have lp := hp.one_lt.le
  have la := ha.one_lt.le
  rcases lt_trichotomy p a with lt|e|gt
  · exact (w.symm.skip v la hb lp hq lt le_rfl ha).elim
  · obtain ⟨_,f,u⟩ := w 0
    have s := w.equal_sum v lp hq la hb
    rw [←e,show b=q by omega] at u
    exact ⟨e,unique_time v lp (by omega) f u⟩
  exact (w.skip v lp hq la hb gt le_rfl hp).elim

theorem injective (v : Valid M o z) :
    Function.Injective (fun s : {p : ℕ // p.Prime} × ℕ =>
      run M (stream o s.1.val) s.2) := by
  rintro ⟨⟨p,hp⟩,i⟩ ⟨⟨a,ha⟩,j⟩ e
  change run M (stream o p) i=run M (stream o a) j at e
  obtain ⟨y,g⟩ := total v hp i
  obtain ⟨rfl,rfl⟩ := distinct v hp ha g (e.symm.trans g)
  rfl

def ray (s : Fin k) : Config k := (s,fun i => decide (0 ≤ i))

theorem capacity (v : Valid M o z) {ι : Type} [Fintype ι]
    (p n : ι → ℕ) (pr : ∀ i, (p i).Prime)
    (inj : Function.Injective (fun i => (p i,n i))) (states : ι → Fin k)
    (tape : ℤ → Bool)
    (hit : ∀ i, run M (stream o (p i)) (n i)=some (states i,tape)) :
    Fintype.card ι ≤ k := by
  have unique : Function.Injective states := by
    intro i j eq
    have a := hit i
    rw [eq] at a
    obtain ⟨f,g⟩ := distinct v (pr i) (pr j) a (hit j)
    exact inj (Prod.ext f g)
  simpa using Fintype.card_le_of_injective states unique

theorem escapes {s : ℕ → Fin k} (v : Valid M o z) (hp : p.Prime)
    (g : run M (stream o p) n=some (ray (s 0)))
    (wipe : ∀ i, i < k → act M (s i) true=some (false,true,s (i+1))) : False := by
  have hit (i : ℕ) (hi : i ≤ k) : run M (stream o p) (n+i)=some (ray (s i)) := by
    induction i with
    | zero => exact g
    | succ i ih =>
      have step' : step M (ray (s i))=some (ray (s (i+1))) := by
        have e : (M (s i)).2=some (false,true,s (i+1)) := wipe i hi
        simp only [step,ray,le_refl,decide_true,↓reduceIte,e,Option.map_some]
        apply congrArg some
        refine Prod.ext rfl ?_
        funext x
        change (if x+(1:ℤ)=0 then false else decide (0 ≤ x+1)) = decide (0 ≤ x)
        split
        · exact (decide_eq_false (by omega)).symm
        simp only [decide_eq_decide]
        omega
      change (run M (stream o p) (n+i)).bind _ = _
      rw [ih (by omega)]
      exact step'
  have cap := capacity (ι:=Fin (k+1)) v (fun _ => p) (fun i => n+i.val)
    (fun _ => hp) (by
      intro i j e
      have eq : n+i.val=n+j.val := congrArg Prod.snd e
      exact Fin.ext (by omega))
    (fun i => s i.val) (fun i => decide (0 ≤ i)) (fun i => hit i (by omega))
  simp at cap

end Goldbach18.Seed59
#print axioms Goldbach18.Seed59.injective
#print axioms Goldbach18.Seed59.capacity
#print axioms Goldbach18.Seed59.escapes

