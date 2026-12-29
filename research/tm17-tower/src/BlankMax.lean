import Target17
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Find
/-! Exact halting-budget reformulation of PublicGoal. Only successful
transitions count. No effective evaluation of the maximum is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace TM17.Budget
open Rows
variable {k t u v m n : ℕ} {M : Machine k} {x y : Config k}

theorem haltSuffix (g : run M x u=some y) :
    HaltAt M x (u+t) ↔ HaltAt M y t := by
  unfold HaltAt
  rw [run_add,g,Option.bind_some]

theorem noLater (stop : HaltAt M x t) (h : t<u) : run M x u=none := by
  obtain ⟨y,path,dead⟩ := stop
  rw [show u=t+(1+(u-t-1)) by omega,run_add,path,Option.bind_some,run_add]
  change (step M y).bind _=none
  rw [dead]
  rfl

theorem uniqueStop (a : HaltAt M x t) (b : HaltAt M x u) : t=u := by
  rcases lt_trichotomy t u with h|h|h
  · obtain ⟨_,e,_⟩ := b
    rw [noLater a h] at e
    contradiction
  · exact h
  obtain ⟨_,e,_⟩ := a
  rw [noLater b h] at e
  contradiction

theorem injectiveBeforeStop (a : HaltAt M x t) (ht : u≤t) (hv : v≤t)
    (g : run M x u=some y) (h : run M x v=some y) : u=v := by
  have p := (haltSuffix (t:=t-u) g).mp (by rwa [show u+(t-u)=t by omega])
  have q := (haltSuffix (t:=t-v) h).mp (by rwa [show v+(t-v)=t by omega])
  have := uniqueStop p q
  omega

def Least (m : ℕ) : Prop := Bad m ∧ ∀ n, Bad n → m≤n

theorem leastExists (h : ∃ n, Bad n) : ∃ m, Least m := by
  classical
  exact ⟨Nat.find h,Nat.find_spec h,fun _ a => Nat.find_min' h a⟩

def quiet : Machine 17 := fun s => (some (false,true,s),none)

theorem quietRun (t : ℕ) : run quiet (blank 0) t=some (blank 0) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (run quiet (blank 0) t).bind _=_
    rw [ih,Option.bind_some]
    apply congrArg some
    apply Prod.ext
    · rfl
    funext i
    simp [blank]

theorem quietNever (t : ℕ) : ¬HaltAt quiet (blank 0) t := by
  rintro ⟨x,g,h⟩
  rw [quietRun] at g
  obtain rfl := Option.some.inj g
  contradiction

def Delay (m : ℕ) : Prop :=
  ∃ M : Machine 17, ∃ t, HaltAt M (blank 0) t ∧ m≤2*t+4

/-- Nonconstructive selection. No forward implication connecting an
arbitrary long-lived machine to number theory is required on its own. -/
theorem leastCriterion : PublicGoal ↔ ∀ m, Least m → Delay m := by
  rw [matchesGoal]
  constructor
  · rintro ⟨M,iff,timing⟩ m ⟨bad,least⟩
    obtain ⟨t,hit⟩ := iff.mpr ⟨m,bad⟩
    obtain ⟨n,b,e⟩ := timing t hit
    exact ⟨M,t,hit,(least n b).trans e⟩
  intro enough
  by_cases ex : ∃ n, Bad n
  · obtain ⟨m,h⟩ := leastExists ex
    obtain ⟨M,t,g,lo⟩ := enough m h
    refine ⟨M,iff_of_true ⟨t,g⟩ ex,?_⟩
    intro u hit
    exact ⟨m,h.1,by rw [uniqueStop hit g];exact lo⟩
  exact ⟨quiet,iff_of_false (fun ⟨t,h⟩ => quietNever t h) ex,
    fun t hit => (quietNever t hit).elim⟩

theorem branches {α : Type} (cover : ℕ → α → Prop)
    (split : ∀ m, Least m → ∃ i, cover m i)
    (paid : ∀ i m, Least m → cover m i → Delay m) : PublicGoal := by
  apply leastCriterion.mpr
  intro m h
  obtain ⟨i,a⟩ := split m h
  exact paid i m h a

noncomputable def cost (M : Machine k) (x : Config k) : ℕ := by
  classical
  exact if h : ∃ t, HaltAt M x t then Nat.find h else 0

theorem costHit (a : HaltAt M x t) : cost M x=t := by
  classical
  have h : ∃ t, HaltAt M x t := ⟨t,a⟩
  rw [cost,dite_eq_left h]
  exact uniqueStop (Nat.find_spec h) a

theorem costPos (h : 0<cost M x) : HaltAt M x (cost M x) := by
  classical
  by_cases ex : ∃ t, HaltAt M x t
  · obtain ⟨t,a⟩ := ex
    rw [costHit a]
    exact a
  rw [cost,dite_eq_right ex] at h
  omega

/-- Maximal number of completed transitions before an undefined move.
Programs with no halt receive cost zero. -/
noncomputable def busy (k : ℕ) [NeZero k] : ℕ :=
  Finset.univ.sup (fun P : Machine k => cost P (blank 0))

theorem capped [NeZero k] (a : HaltAt M (blank 0) t) : t≤busy k := by
  rw [←costHit a]
  exact Finset.le_sup (f:=fun P : Machine k => cost P (blank 0)) (Finset.mem_univ M)

theorem attained (k : ℕ) [NeZero k] : ∃ M : Machine k, HaltAt M (blank 0) (busy k) := by
  let e : Machine k := fun _ => (none,none)
  by_cases h : busy k=0
  · rw [h]
    exact ⟨e,blank 0,rfl,rfl⟩
  obtain ⟨M,_,eq⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨e,Finset.mem_univ e⟩
    (fun P => cost P (blank 0))
  change busy k=cost M (blank 0) at eq
  exact ⟨M,by rw [eq];exact costPos (by omega)⟩

theorem delayIff (m : ℕ) : Delay m ↔ m≤2*busy 17+4 := by
  constructor
  · rintro ⟨M,t,hit,lo⟩
    have := capped hit
    omega
  intro enough
  obtain ⟨M,g⟩ := attained 17
  exact ⟨M,_,g,enough⟩

theorem exactGoal : PublicGoal ↔ ∀ m, Least m → m≤2*busy 17+4 := by
  simp only [leastCriterion,delayIff]

theorem finiteWindow :
    PublicGoal ↔ ((∀ n, n≤2*busy 17+4 → ¬Bad n) → ∀ n, ¬Bad n) := by
  rw [exactGoal]
  constructor
  · intro h good n b
    obtain ⟨m,least⟩ := leastExists ⟨n,b⟩
    exact good m (h m least) least.1
  intro h m least
  by_contra! tooLate
  exact h (fun n lo b => by have := least.2 n b;omega) m least.1

end TM17.Budget
#print axioms TM17.Budget.leastCriterion
#print axioms TM17.Budget.branches
#print axioms TM17.Budget.exactGoal
#print axioms TM17.Budget.finiteWindow
