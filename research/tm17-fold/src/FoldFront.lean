import FoldInterval
/-! The successful pass through the right-composite obstruction at 98.
The last lemma forbids a completely silent repair of a prescribed action log. -/
set_option autoImplicit false
namespace TM17.Fold
open GB18FixedTape
open Rows (EarlierClear Bad BlankSpec)

theorem pivot {p q i j : ℕ} (lt : i≤p) (lo : 3≤i) (qlo : 3≤q) (odd : i%2=1)
    (same : p+q=i+j) (clear : EarlierClear (i+j) j) :
    ∃ t, run program (pair p q) t=some (pair i j) := by
  induction p using Nat.strong_induction_on generalizing q with
  | ind p ih =>
    by_cases e : i=p
    · obtain rfl := e
      obtain rfl : q=j := by omega
      exact ⟨0,rfl⟩
    rcases Blank.testPair p q (by omega) qlo with ⟨a,b,_⟩|⟨_,r,_,_,decr,step,t,h⟩
    · have := clear p q ((GB18Fixed.Relative.prime _).mp a)
        ((GB18Fixed.Relative.prime _).mp b) same
      omega
    have le : i≤r := by
      rcases step with one|⟨pp,two⟩
      · omega
      have := Blank.oddPrime p pp (by omega)
      omega
    obtain ⟨u,g⟩ := ih r decr (q:=p+q-r) le (by omega) (by omega)
    refine ⟨t+u,?_⟩
    rw [run_add,lift h,Option.bind_some,g]

theorem solution {p q : ℕ} (lo : 3≤p) (hi : 3≤q) (a : p.Prime) (b : q.Prime) :
    ∃ t, run program (pair p q) t=some (stage (p+q+2)) := by
  rcases Blank.testPair p q lo hi with ⟨_,_,t,h⟩|⟨bad,_⟩
  · have step := lift h
    rw [show p+q-1=p+q+2-3 by omega] at step
    exact ⟨t,step⟩
  exact (bad ⟨(GB18Fixed.Relative.prime _).mpr a,(GB18Fixed.Relative.prime _).mpr b⟩).elim

private theorem first98 : EarlierClear 98 19 := by
  have h : ∀ b : ℕ, b<19 → b.Prime → ¬(98-b).Prime := by decide +kernel
  intro a b pa pb eq
  by_contra! lt
  exact h b lt pb (by rwa [show 98-b=a by omega])

theorem row98 :
    ∃ t u v w z, trace t=some (stage 98) ∧
      trace (t+u)=some (pair 89 9) ∧ trace (t+u+v)=some (pair 83 15) ∧
      trace (t+u+v+w)=some (pair 79 19) ∧ trace (t+u+v+w+z)=some (stage 100) := by
  have early {a b : ℕ} (e : a+b=98) (g : b≤19) : EarlierClear (a+b) b := by
    rw [e]
    exact fun _ _ pa pb eq => g.trans (first98 _ _ pa pb eq)
  obtain ⟨t,d⟩ := enters (n:=98) (by decide) (by decide) (fun _ h => shortRange (by omega))
  obtain ⟨u,f⟩ := pivot (p:=95) (q:=3) (i:=89) (j:=9)
    (by decide) (by decide) (by decide) (by decide) rfl (early rfl (by decide))
  obtain ⟨v,g⟩ := pivot (p:=89) (q:=9) (i:=83) (j:=15)
    (by decide) (by decide) (by decide) (by decide) rfl (early rfl (by decide))
  obtain ⟨w,h⟩ := pivot (p:=83) (q:=15) (i:=79) (j:=19)
    (by decide) (by decide) (by decide) (by decide) rfl first98
  obtain ⟨z,k⟩ := solution (p:=79) (q:=19) (by decide) (by decide) (by decide) (by decide)
  change trace t=some (pair 95 3) at d
  have add {a b : ℕ} {x y : Config 17} (e : trace a=some x)
      (j : run program x b=some y) : trace (a+b)=some y := by
    unfold trace at *
    rw [run_add,e,Option.bind_some,j]
  exact ⟨t,u,v,w,z,d,add d f,add (add d f) g,add (add (add d f) g) h,
    add (add (add (add d f) g) h) k⟩

namespace Data
theorem mustDiverge {k : ℕ} {M : Machine k} {s : Fin k}
    (small : k≤17) (hole : ∃ a b, act M a b=none) (ok : BlankSpec M s) :
    ∃ t<1541, ∃ x w d v, run M (blank s) t=some x ∧ act M x.1 (x.2 0)=some (w,d,v) ∧
      (w,d)≠(wr t,rt t) := by
  have neg : ¬Records M s := fun h => Nat.not_le_of_gt (by omega) (needMore h hole)
  have live (t : ℕ) (u : t≤1541) : ∃ x, run M (blank s) t=some x := by
    induction t with
    | zero => exact ⟨_,rfl⟩
    | succ t ih =>
      obtain ⟨x,h⟩ := ih (by omega)
      change ∃ y, (run M (blank s) t).bind (step M)=some y
      rw [h,Option.bind_some]
      cases d : step M x with
      | some y => exact ⟨_,rfl⟩
      | none =>
        obtain ⟨n,b,bd⟩ := ok.2 t ⟨x,h,d⟩
        exact (shortRange (by omega) b).elim
  by_contra! bad
  apply neg
  intro t u
  obtain ⟨y,h⟩ := live (t+1) u
  change (run M (blank s) t).bind (step M)=some y at h
  obtain ⟨x,a,b⟩ := Option.bind_eq_some_iff.mp h
  unfold step at b
  obtain ⟨⟨w,d,v⟩,e,_⟩ := Option.map_eq_some_iff.mp b
  have g := bad t u x w d v a e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj g
  exact ⟨x,v,a,e⟩
end Data
end TM17.Fold
#print axioms TM17.Fold.pivot
#print axioms TM17.Fold.row98
#print axioms TM17.Fold.Data.mustDiverge

