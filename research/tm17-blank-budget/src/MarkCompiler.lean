import FirstMark
/-! One marked cell as a resource. An extra prefix state charges
exactly one transition. A spare 0-slot permits reusing the state set. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace TM17.Budget
open Rows
variable {k t u d m : ℕ} {M : Machine k} {x y : Config k} {s p q : Fin k}

def embed (x : Config k) : Config (k+1) := (x.1.succ,x.2)
def raiseMove (a : Move k) : Move (k+1) := (a.1,a.2.1,a.2.2.succ)

def addState (M : Machine k) (q : Fin k) (bit : Bool) : Machine (k+1) :=
  Fin.cases (some (bit,true,q.succ),none)
    (fun s => ((M s).1.map raiseMove,(M s).2.map raiseMove))

theorem embedStep (M : Machine k) (q : Fin k) (b : Bool) (x : Config k) :
    step (addState M q b) (embed x)=(step M x).map embed := by
  simp only [step,addState,embed,Fin.cases_succ]
  by_cases h : x.2 0=true
  · simp only [h,ite_true];cases (M x.1).2 <;> rfl
  simp only [Bool.eq_false_iff.mpr h,Bool.false_eq_true,ite_false];cases (M x.1).1 <;> rfl

theorem embedRun (M : Machine k) (q : Fin k) (b : Bool) (x : Config k) (t : ℕ) :
    run (addState M q b) (embed x) t=(run M x t).map embed := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (run (addState M q b) (embed x) t).bind _=((run M x t).bind _).map embed
    rw [ih]
    cases run M x t with
    | none => rfl
    | some a => exact embedStep M q b a

theorem embedHalt (M : Machine k) (q : Fin k) (b : Bool) (x : Config k) (t : ℕ) :
    HaltAt (addState M q b) (embed x) t ↔ HaltAt M x t := by
  constructor
  · rintro ⟨z,g,h⟩
    rw [embedRun] at g
    obtain ⟨a,path,rfl⟩ := Option.map_eq_some_iff.mp g
    rw [embedStep] at h
    exact ⟨a,path,by cases e : step M a with
      | none => rfl
      | some w => rw [e] at h; contradiction⟩
  · rintro ⟨z,g,h⟩
    exact ⟨embed z,by rw [embedRun,g];rfl,by rw [embedStep,h];rfl⟩

theorem compileMark (M : Machine k) (q : Fin k) (t : ℕ) :
    HaltAt (addState M q true) (blank 0) (1+t) ↔ HaltAt M (mark q) t := by
  have g : run (addState M q true) (blank 0) 1=some (embed (mark q)) :=
    markStep (M:=addState M q true) (p:=0) (q:=q.succ) rfl
  exact (haltSuffix g).trans (embedHalt M q true _ _)

theorem compileBlank (M : Machine k) (q : Fin k) (t : ℕ) :
    HaltAt (addState M q false) (blank 0) (1+t) ↔ HaltAt M (blank q) t := by
  have g : run (addState M q false) (blank 0) 1=some (embed (blank q)) := by
    change step (addState M q false) (blank 0)=_
    simp only [step,blank,Bool.false_eq_true,ite_false,addState,Fin.cases_zero,Option.map_some]
    apply congrArg some
    apply Prod.ext
    · rfl
    funext i
    simp [embed]
  exact (haltSuffix g).trans (embedHalt M q false _ _)

theorem busyIncreases (k : ℕ) [NeZero k] : 1+busy k ≤ busy (k+1) := by
  obtain ⟨M,g⟩ := attained k
  exact capped ((compileBlank M 0 _).mpr g)

noncomputable def markedMax (k : ℕ) [NeZero k] : ℕ :=
  Finset.univ.sup (fun z : Machine k × Fin k => cost z.1 (mark z.2))

theorem markedCap [NeZero k] (h : HaltAt M (mark q) t) : t≤markedMax k := by
  rw [←costHit h]
  exact Finset.le_sup (f:=fun z : Machine k × Fin k => cost z.1 (mark z.2))
    (Finset.mem_univ (M,q))

theorem markedAttained (k : ℕ) [NeZero k] :
    ∃ M : Machine k, ∃ q, HaltAt M (mark q) (markedMax k) := by
  let e : Machine k := fun _ => (none,none)
  by_cases h : markedMax k=0
  · rw [h]
    exact ⟨e,0,mark 0,rfl,rfl⟩
  obtain ⟨⟨M,q⟩,_,eq⟩ := Finset.exists_mem_eq_sup Finset.univ
    ⟨(e,0),Finset.mem_univ (e,0)⟩
    (fun z : Machine k × Fin k => cost z.1 (mark z.2))
  change markedMax k=cost M (mark q) at eq
  exact ⟨M,q,by rw [eq];exact costPos (by omega)⟩

theorem bounds (k : ℕ) [NeZero k] :
    busy k ≤ markedMax k+k ∧ 1+markedMax k ≤ busy (k+1) := by
  constructor
  · by_cases long : k≤busy k
    · obtain ⟨M,d,q,u,boot,g,e⟩ := (markEquivalent k _ long).mp (attained k)
      have := boot.1
      have := markedCap g
      omega
    omega
  obtain ⟨M,q,h⟩ := markedAttained k
  exact capped ((compileMark M q _).mpr h)

def avoid (M : Machine k) (x : Config k) (s : Fin k) (t : ℕ) : Prop :=
  ∀ i, i≤t → ∀ z, run M x i=some z → z.1=s → z.2 0=true

def reuse (M : Machine k) (s q : Fin k) : Machine k :=
  fun r => (if r=s then some (true,true,q) else (M r).1,(M r).2)

theorem reuseStep (h : x.1=s → x.2 0=true) :
    step (reuse M s q) x=step M x := by
  by_cases e : x.1=s
  · simp [step,reuse,h e]
  simp [step,reuse,e]

theorem reuseRun (h : avoid M x s t) (le : u≤t) :
    run (reuse M s q) x u=run M x u := by
  induction u with
  | zero => rfl
  | succ u ih =>
    change (run (reuse M s q) x u).bind _=(run M x u).bind _
    rw [ih (by omega)]
    cases e : run M x u with
    | none => rfl
    | some z => exact reuseStep (h u (by omega) z e)

theorem reuseHalt (h : avoid M (mark q) s t) (g : HaltAt M (mark q) t) :
    HaltAt (reuse M s q) (blank s) (1+t) := by
  have boot : run (reuse M s q) (blank s) 1=some (mark q) :=
    markStep (M:=reuse M s q) (p:=s) (by simp [reuse])
  apply (haltSuffix boot).mpr
  obtain ⟨y,past,dead⟩ := g
  exact ⟨y,by rw [reuseRun h le_rfl,past],by rw [reuseStep (h t le_rfl y past),dead]⟩

end TM17.Budget
#print axioms TM17.Budget.compileMark
#print axioms TM17.Budget.busyIncreases
#print axioms TM17.Budget.bounds
#print axioms TM17.Budget.reuseHalt
