import MapTree
/-! Classification of all machines, allowing extra states,
unknown head symbols, and an arbitrary physical starting tape. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
namespace QuickMap
open ZeroStart QuickStream
abbrev Q16 := Fin 16
variable {σ : Type} {p : Rules σ} {f : Q16 → σ} {k : ℕ}

def phase (i : ℕ) : Q16 :=
  if i<186 then state i else if i<189 then 13 else
  if i=189 then 2 else if i=190 then 0 else 6

def right (i : ℕ) : Bool := if i<186 then direction i else decide (i<189)
def location (i : ℕ) : Int :=
  if i<186 then pos i else if i<189 then (i:Int)-186 else 192-(i:Int)

theorem locations : location 0=0 ∧ ∀ i : Fin 192,
    location (i.val+1)=location i.val + (if right i.val then 1 else -1) := by decide +kernel

/-- The candidate visits f (phase i) at the prescribed head location.
No bound or support condition on physical tapes. -/
structure Track (p : Rules σ) (f : Q16 → σ) (k : ℕ) where
  tape : ℕ → Int → Bool
  written : ℕ → Bool
  action : ∀ i, i < k → p (f (phase i)) (tape i (location i)) =
      some (written i,right i,f (phase (i+1)))
  update : ∀ i, i < k → ∀ x, tape (i+1) x=if x=location i then written i else tape i x

variable (a : Track p f k)
include a
def firstWalk (h : 186 ≤ k) : Walk p f where
  tape := a.tape
  written := a.written
  action i hi := by
    have e : phase (i+1)=state (i+1) := by
      by_cases b : i+1<186
      · exact ite_eq_left b
      rw [show i+1=186 by omega];rfl
    have s := a.action i (hi.trans_le h)
    rw [e] at s
    simpa only [phase,location,right,ite_eq_left hi] using s
  update i hi x := by
    simpa only [location,ite_eq_left hi] using a.update i (hi.trans_le h) x

theorem rigidity (h : 186≤k) :
    Function.Injective f ∧ (∀ q b, ∃ w d q', p (f q) b=some (w,d,f q')) ∧
    ∃ x y z : Bool, ∀ q b, p (f q) b=some (lift f (recolor x y z q b)) := by
  let c := abstractCase (firstWalk a h)
  exact ⟨injective c,trapped c,_,_,_,classify c⟩

theorem bound [Fintype σ] (h : 186≤k) :
    16 ≤ Fintype.card σ ∧ ((∃ q b, p q b=none) → 17 ≤ Fintype.card σ) := by
  have inj := (rigidity a h).1
  have e := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin] at e
  refine ⟨e,?_⟩
  rintro ⟨q,b,m⟩
  by_contra! small
  have eq : Fintype.card Q16=Fintype.card σ := by rw [Fintype.card_fin];omega
  obtain ⟨s,rfl⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,eq⟩).2 q
  obtain ⟨w,d,q',v⟩ := (rigidity a h).2.1 s b
  rw [m] at v;contradiction

def machine (b d : Bool) : Rules Q16 := fun q z => some (recolor false b d q z)

theorem four (h : 186≤k) (blank : ∀ x, a.tape 0 x=false) :
    ∃ y z, ∀ q b, p (f q) b=some (lift f (recolor false y z q b)) := by
  let c := abstractCase (firstWalk a h)
  have e : pAt c 0=false := blank 0
  refine ⟨pAt c 1,pAt c 42,fun q b => ?_⟩
  have t := classify c q b
  rw [e] at t
  exact t

theorem two (h : 192≤k) (blank : ∀ x, a.tape 0 x=false) :
    ∃ y, ∀ q b, p (f q) b=some (lift f (recolor false y false q b)) := by
  obtain ⟨y,z,v⟩ := four a (by omega) blank
  have inj := (rigidity a (by omega)).1
  have t : a.tape 191 1 = a.written 187 := by
    rw [a.update 190 (by omega) 1,a.update 189 (by omega) 1,
      a.update 188 (by omega) 1,a.update 187 (by omega) 1]
    rfl
  have one : p (f 13) (a.tape 187 1)=some (a.written 187,true,f 13) := a.action 187 (by omega)
  have last : p (f 6) (a.tape 191 1)=some (a.written 191,false,f 6) := a.action 191 (by omega)
  rw [v,Option.some.injEq,Prod.mk.injEq,Prod.mk.injEq] at one
  rw [v,t,←one.1,Option.some.injEq,Prod.mk.injEq,Prod.mk.injEq] at last
  have test : ∀ y z x : Bool, (recolor false y z 13 x).2.2=13 →
      (recolor false y z 6 (recolor false y z 13 x).1).2.2=6 → z=false := by decide +kernel
  have a₁ := inj one.2.2
  have b₁ := inj last.2.2
  have d := test y z (a.tape 187 1) a₁ b₁
  exact ⟨y,d ▸ v⟩

end QuickMap
#print axioms QuickMap.rigidity
#print axioms QuickMap.bound
#print axioms QuickMap.four
#print axioms QuickMap.two
