import FoldRows
/-! Unit speed, periodic runs and the endpoints of our unary words. -/
set_option autoImplicit false
namespace TM17

theorem radius {k : ℕ} {M : Machine k} {s : Fin k} {x : Config k} {t : ℕ}
    (h : run M (blank s) t=some x) (i : ℤ) (one : x.2 i=true) :
    -(t:ℤ)≤i ∧ i≤(t:ℤ) := by
  induction t generalizing i x with
  | zero =>
    obtain rfl := Option.some.inj h
    contradiction
  | succ t ih =>
    change (run M (blank s) t).bind (step M)=some x at h
    obtain ⟨y,g,a⟩ := Option.bind_eq_some_iff.mp h
    unfold step at a
    obtain ⟨⟨w,d,u⟩,_,rfl⟩ := Option.map_eq_some_iff.mp a
    let j := i+(if d then (1:ℤ) else -1)
    change (if j=0 then w else y.2 j)=true at one
    have near : i-1≤j ∧ j≤i+1 := by unfold j; split <;> omega
    by_cases e : j=0
    · omega
    rw [ite_eq_right e] at one
    have := ih g j one
    omega

theorem periodic {k : ℕ} {M : Machine k} {x : Config k} {i j : ℕ}
    (lt : i<j) (eq : run M x i=run M x j)
    (t : ℕ) (ge : i≤t) (m : ℕ) :
    run M x t=run M x (t+m*(j-i)) := by
  have later (s : ℕ) (lo : i≤s) :
      run M x s=run M x (s+(j-i)) := by
    have g : run M x (i+(s-i))=run M x (j+(s-i)) := by
      rw [run_add,run_add,eq]
    rwa [show i+(s-i)=s by omega,show j+(s-i)=s+(j-i) by omega] at g
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul,←Nat.add_assoc]
    exact ih.trans (later _ (by omega))

theorem earlier {k : ℕ} {M : Machine k} {x : Config k} {i j : ℕ}
    (lt : i<j) (eq : run M x i=run M x j) (t : ℕ) :
    ∃ u<j, run M x u=run M x t := by
  by_cases small : t<j
  · exact ⟨t,small,rfl⟩
  have a := Nat.mod_lt (t-i) (show 0<j-i by omega)
  let u := i+(t-i)%(j-i)
  have e : u+((t-i)/(j-i))*(j-i)=t := by
    unfold u
    rw [Nat.add_assoc,Nat.mul_comm ((t-i)/(j-i)),Nat.mod_add_div]
    omega
  refine ⟨u,by unfold u;omega,?_⟩
  have z := periodic lt eq u (by unfold u;omega) ((t-i)/(j-i))
  rwa [e] at z

namespace Fold
open GB18FixedTape
open GB18FixedTape.IntegerTape (read)

theorem onPair (p q : ℕ) (i : ℤ) :
    (pair p q).2 i=GB18FixedTape.IntegerTape.symbol
      (Blank.pair p q).left (Blank.pair p q).right i := by
  change GB18FixedTape.IntegerTape.symbol _ _ (0+i-0)=_
  rw [Int.zero_add,Int.sub_zero]

theorem lastOne (p q : ℕ) : (pair (p+1) q).2 (.negSucc (p+1))=true := by
  rw [onPair]
  change read (zeros p [true,true,false,false,false]) (p+1)=true
  induction p with
  | zero => rfl
  | succ p ih =>
    simp only [zeros,List.replicate_succ,List.cons_append,IntegerTape.read,List.tail_cons] at ih ⊢
    exact ih

private theorem word (q k : ℕ) : read (ones q [false]) k=decide (k<q) := by
  induction q generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => simp [ones,IntegerTape.read]
  | succ q ih =>
    rw [GB18FixedTape.one]
    cases k with
    | zero => simp [IntegerTape.read]
    | succ k => simpa [IntegerTape.read] using ih k

theorem rightOfPair (p q i : ℕ) :
    (pair p q).2 (.ofNat (i+1))=decide (i<q) := by
  rw [onPair]
  exact word q i

theorem pairInject {a b : ℕ} (h : pair 1 a=pair 1 b) : a=b := by
  have e (i : ℕ) : decide (i<a)=decide (i<b) := by rw [←rightOfPair 1,←rightOfPair 1,h]
  by_contra! ne
  rcases lt_or_gt_of_ne ne with lt|gt
  · have := e a
    simp [lt] at this
  · have := e b
    simp [gt] at this

theorem bounded {i j : ℕ} (lt : i<j) (eq : trace i=trace j)
    {t : ℕ} {x : Config 17} (a : trace t=some x)
    (z : ℤ) (e : x.2 z=true) : -(j:ℤ)<z ∧ z<(j:ℤ) := by
  unfold trace start at eq
  obtain ⟨u,small,h⟩ := earlier lt eq t
  have := radius (h.trans a) z e
  omega

theorem repeatForcesFailure {i j : ℕ} (lt : i<j) (eq : trace i=trace j) :
    ∃ n, Least n := by
  apply leastOfExists
  by_contra! good
  obtain ⟨t,h⟩ := enters (n:=2*j+6) (by omega) (by omega) (fun m _ => good m)
  change trace t=some (pair (2*j+6-3) 3) at h
  rw [show 2*j+6-3=2*j+2+1 by omega] at h
  have := bounded lt eq h _ (lastOne _ _)
  omega

end Fold
end TM17
#print axioms TM17.radius
#print axioms TM17.earlier
#print axioms TM17.Fold.repeatForcesFailure

