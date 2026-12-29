import BlankMax
/-! Factor the exact blank criterion through the first nonzero write.
The startup certificate belongs to the very same transition table. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace TM17.Budget
open Rows
variable {k t u d m : ℕ} {M : Machine k} {x y : Config k} {s p q : Fin k}

def mark (q : Fin k) : Config k := (q,fun i => decide (i= -1))

def mirror (x : Config k) : Config k := (x.1,fun i => x.2 (-i))
def reverseMove (a : Move k) : Move k := (a.1,!a.2.1,a.2.2)
def reflect (M : Machine k) : Machine k := fun s =>
  ((M s).1.map reverseMove,(M s).2.map reverseMove)

theorem mirrorBlank (s : Fin k) : mirror (blank s)=blank s := rfl

theorem mirrorStep (M : Machine k) (x : Config k) :
    step (reflect M) (mirror x)=(step M x).map mirror := by
  let a := if x.2 0 then (M x.1).2 else (M x.1).1
  have e : (if (mirror x).2 0 then (reflect M x.1).2 else (reflect M x.1).1)=
      a.map reverseMove := by
    simp only [mirror,neg_zero,reflect,a]
    split <;> rfl
  unfold step
  change (if (mirror x).2 0 then (reflect M x.1).2 else (reflect M x.1).1).map _=_
  rw [e]
  unfold a
  dsimp only
  cases (if x.2 0 then (M x.1).2 else (M x.1).1) with
  | none => rfl
  | some a =>
    rcases a with ⟨w,b,z⟩
    apply congrArg some
    apply Prod.ext
    · rfl
    funext i
    cases b <;> simp only [reverseMove,mirror,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,ite_false,ite_true] <;>
      split <;> split <;> first | rfl | omega | (apply congrArg x.2; omega)

theorem mirrorRun (M : Machine k) (x : Config k) (t : ℕ) :
    run (reflect M) (mirror x) t=(run M x t).map mirror := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (run (reflect M) (mirror x) t).bind _=((run M x t).bind _).map mirror
    rw [ih]
    cases run M x t with
    | none => rfl
    | some z => exact mirrorStep M z

theorem mirrorStop (h : HaltAt M x t) : HaltAt (reflect M) (mirror x) t := by
  obtain ⟨z,g,end'⟩ := h
  exact ⟨mirror z,by rw [mirrorRun,g];rfl,by rw [mirrorStep,end'];rfl⟩

theorem markStep (h : (M p).1=some (true,true,q)) :
    step M (blank p)=some (mark q) := by
  simp only [step,blank,Bool.false_eq_true,ite_false,h,Option.map_some,ite_true]
  apply congrArg some
  apply Prod.ext
  · rfl
  funext i
  change (if i+1=0 then true else false)=decide (i= -1)
  split
  · symm; exact decide_eq_true (by omega)
  symm; exact decide_eq_false (by omega)

def White (M : Machine k) (s : Fin k) (i : ℕ) : Prop :=
  ∃ z, run M (blank s) i=some (blank z)

/-- A halting computation of length at least k cannot stay on blank
tapes at times 0 through k. Their controls would be k+1 distinct states. -/
theorem firstNonwhite (a : HaltAt M (blank s) t) (long : k≤t) :
    ∃ d, d<k ∧ (∀ i, i≤d → White M s i) ∧ ¬White M s (d+1) := by
  classical
  have ex : ∃ i, i≤k ∧ ¬White M s i := by
    by_contra! h
    have paths (i : Fin (k+1)) : ∃ z, run M (blank s) i.val=some (blank z) :=
      h i.val (by omega)
    let f : Fin (k+1) → Fin k := fun i => Classical.choose (paths i)
    have spec (i : Fin (k+1)) : run M (blank s) i.val=some (blank (f i)) :=
      Classical.choose_spec (paths i)
    have inj : Function.Injective f := by
      intro i j e
      have g := spec i
      rw [e] at g
      exact Fin.ext (injectiveBeforeStop a (by omega) (by omega) g (spec j))
    have count := Fintype.card_le_of_injective f inj
    rw [Fintype.card_fin,Fintype.card_fin] at count
    omega
  let j := Nat.find ex
  obtain ⟨hi,no⟩ : j≤k ∧ ¬White M s j := Nat.find_spec ex
  have nz : j≠0 := by
    intro e
    rw [e] at no
    exact no ⟨s,rfl⟩
  have past (i : ℕ) (le : i≤j-1) : White M s i := by
    by_contra bad
    exact Nat.find_min ex (show i<j by omega) ⟨by omega,bad⟩
  exact ⟨j-1,by omega,past,by rwa [show j-1+1=j by omega]⟩

theorem writesFirst (a : HaltAt M (blank s) t) (long : k≤t) :
    ∃ d p b q, d<k ∧ (∀ i, i≤d → White M s i) ∧
    run M (blank s) d=some (blank p) ∧ (M p).1=some (true,b,q) := by
  obtain ⟨d,small,past,notBlank⟩ := firstNonwhite a long
  obtain ⟨p,path⟩ := past d le_rfl
  obtain ⟨z,g,_⟩ := a
  rw [show t=d+(1+(t-d-1)) by omega,run_add,path,Option.bind_some,run_add] at g
  change (step M (blank p)).bind _=some z at g
  have act : ∃ w b q, (M p).1=some (w,b,q) := by
    cases h : (M p).1 with
    | none =>
      have dead : step M (blank p)=none := by simp [step,blank,h]
      rw [dead] at g
      contradiction
    | some op => exact ⟨op.1,op.2.1,op.2.2,rfl⟩
  obtain ⟨w,b,q,h⟩ := act
  cases w with
  | true => exact ⟨d,p,b,q,small,past,path,h⟩
  | false =>
    apply (notBlank _).elim
    refine ⟨q,?_⟩
    rw [run_add,path,Option.bind_some]
    change step M (blank p)=_
    simp only [step,blank,Bool.false_eq_true,ite_false,h,Option.map_some]
    apply congrArg some
    apply Prod.ext
    · rfl
    funext i
    simp

/-- An exact bounded certificate for the startup of a one-mark run.
Up to d the machine is entirely blank, then it writes 1 and moves right. -/
def Boot (M : Machine k) (s : Fin k) (d : ℕ) (q : Fin k) : Prop :=
  d<k ∧ (∀ i, i≤d → White M s i) ∧
    ∃ p, run M (blank s) d=some (blank p) ∧ (M p).1=some (true,true,q)

theorem Boot.start (h : Boot M s d q) :
    run M (blank s) (d+1)=some (mark q) := by
  obtain ⟨_,_,p,path,act⟩ := h
  rw [run_add,path,Option.bind_some]
  exact markStep act

theorem bootNormal (a : HaltAt M (blank s) t) (long : k≤t) :
    ∃ N : Machine k, ∃ d q, (N=M ∨ N=reflect M) ∧ Boot N s d q ∧
      HaltAt N (mark q) (t-(d+1)) := by
  obtain ⟨d,p,b,q,small,past,path,h⟩ := writesFirst a long
  have reset {N : Machine k} (boot : Boot N s d q) (stop : HaltAt N (blank s) t) :
      HaltAt N (mark q) (t-(d+1)) := by
    apply (haltSuffix boot.start).mp
    rwa [show d+1+(t-(d+1))=t by omega]
  cases b with
  | true =>
    have boot : Boot M s d q := ⟨small,past,p,path,h⟩
    exact ⟨M,d,q,Or.inl rfl,boot,reset boot a⟩
  | false =>
    have mirrorPath {z : Fin k} {i : ℕ} (g : run M (blank s) i=some (blank z)) :
        run (reflect M) (blank s) i=some (blank z) := by
      rw [←mirrorBlank s,mirrorRun,g];rfl
    have boot : Boot (reflect M) s d q := by
      refine ⟨small,?_,p,mirrorPath path,by rw [reflect];simp only [h];rfl⟩
      intro i le
      obtain ⟨z,g⟩ := past i le
      exact ⟨z,mirrorPath g⟩
    exact ⟨reflect M,d,q,Or.inr rfl,boot,reset boot (mirrorStop a)⟩

theorem markEquivalent (k t : ℕ) [NeZero k] (long : k≤t) :
    (∃ M : Machine k, HaltAt M (blank 0) t) ↔
    ∃ M : Machine k, ∃ d q u, Boot M 0 d q ∧ HaltAt M (mark q) u ∧ t=d+1+u := by
  constructor
  · rintro ⟨M,stop⟩
    obtain ⟨N,d,q,_,boot,hit⟩ := bootNormal stop long
    have := boot.1
    exact ⟨N,d,q,_,boot,hit,by omega⟩
  rintro ⟨M,d,q,u,boot,hit,rfl⟩
  exact ⟨M,(haltSuffix boot.start).mpr hit⟩

end TM17.Budget
#print axioms TM17.Budget.firstNonwhite
#print axioms TM17.Budget.bootNormal
#print axioms TM17.Budget.markEquivalent
