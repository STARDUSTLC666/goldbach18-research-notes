import BeaconAddress
import BeaconSingle
/-! One tape with two entrances and one entrance with two tapes.
The one-tape existence theorem does not compute the correct entrance. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace TM17.Beacon.Switch

def initial (d b : Bool) : Fin 17 := if d then direction b else 15
def cell (d b : Bool) := d || b
def fee (d b : Bool) := if d then delay b else cost b
def source (d b : Bool) := seed (initial d b) (cell d b)
theorem erase (b : Bool) : act machine 15 b=some (false,false,if b then 2 else 15) := by
  cases b <;> rfl

theorem difference (i : ℤ) : word true i ≠ word false i ↔ i=0 := by
  by_cases same : i=0
  · subst i;decide
  simp [word,same]

theorem ignite (d b : Bool) :
    Boot (initial d b) (cell d b) (if b then 2 else 1) (fee d b) (base b) (pad b) := by
  intro r
  cases d <;> cases b
  · exact toggle false r
  · exact toggle true r
  · exact turn false r
  · exact turn true r

theorem foundIff (d b : Bool) :
    (∃ t, HaltAt (source d b) t) ↔ ∃ k, Bad (base b+4*k) :=
  exactRows (ignite d b) (by cases b <;> decide) (by cases b <;> decide)

theorem charge {d b : Bool} {t : ℕ} (stop : HaltAt (source d b) t) :
    ∃ k, First (base b) k ∧ Bad (base b+4*k) ∧
      fee d b+elapsed (base b) k ≤ t ∧ base b+4*k ≤ t := by
  obtain ⟨k,f,h,a,u⟩ := timeBound (ignite d b)
    (by cases b <;> decide) (by cases b <;> decide) stop
  have big : base b ≤ fee d b := by cases d <;> cases b <;> decide
  exact ⟨k,f,h,a,by omega⟩

theorem cover {n : ℕ} (bad : Bad n) : ∃ b k, n=base b+4*k := by
  obtain ⟨lo,ev⟩ := Plan.badLarge bad
  by_cases q : n%4=0
  · exact ⟨false,n/4-2,by change n=8+_;omega⟩
  exact ⟨true,(n-2)/4-2,by change n=10+_;omega⟩

theorem both (d : Bool) :
    (∃ b t, HaltAt (source d b) t) ↔ ∃ n, Bad n := by
  constructor
  · rintro ⟨b,t,h⟩
    obtain ⟨_,_,w,_⟩ := charge h
    exact ⟨_,w⟩
  rintro ⟨n,h⟩
  obtain ⟨b,k,rfl⟩ := cover h
  exact ⟨b,(foundIff d b).mpr ⟨k,h⟩⟩
/-! Numbering the selected entry zero preserves the tape, every
transition and the stopping time. -/
def swap (a x : Fin 17) : Fin 17 := if x=0 then a else if x=a then 0 else x

theorem twice : ∀ a x : Fin 17, swap a (swap a x)=x := by decide +kernel

def rename (a : Fin 17) (c : Config 17) : Config 17 := (swap a c.1,c.2)
def translate (a : Fin 17) (z : Move 17) : Move 17 := (z.1,z.2.1,swap a z.2.2)

def code (a : Fin 17) : Machine 17 := fun q =>
  let r := machine (swap a q)
  (r.1.map (translate a),r.2.map (translate a))

theorem action (a x : Fin 17) (v : Bool) :
    act (code a) (swap a x) v=(act machine x v).map (translate a) := by
  cases v <;> simp [act,code,twice]

theorem stepMatch (a : Fin 17) (c : Config 17) :
    step (code a) (rename a c)=(step machine c).map (rename a) := by
  change (act (code a) (swap a c.1) (c.2 0)).map (advanceView (rename a c))=_
  rw [action,stepView]
  cases act machine c.1 (c.2 0) <;> rfl

theorem runMatch (a : Fin 17) (c : Config 17) (t : ℕ) :
    run (code a) (rename a c) t=(run machine c t).map (rename a) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (run (code a) (rename a c) t).bind (step (code a)) =
      ((run machine c t).bind (step machine)).map (rename a)
    rw [ih]
    cases run machine c t with
    | none => rfl
    | some y => exact stepMatch a y

def Stop (a : Fin 17) (w : ℤ → Bool) (t : ℕ) :=
  ∃ c : Config 17, run (code a) (0,w) t=some c ∧ step (code a) c=none

theorem stopIff (a : Fin 17) (b : Bool) (t : ℕ) :
    Stop a (word b) t ↔ HaltAt (seed a b) t := by
  have init : ((0,word b) : Config 17) = rename a (seed a b) := by
    simp [rename,seed,swap];exact Eq.symm
  unfold Stop
  rw [init,runMatch]
  unfold HaltAt
  cases run machine (seed a b) t with
  | none => simp
  | some c => simp [stepMatch]
theorem normalized (d b : Bool) :
    (∃ t, Stop (initial d b) (word (cell d b)) t) ↔ ∃ k, Bad (base b+4*k) :=
  (exists_congr (stopIff (initial d b) (cell d b))).trans (foundIff d b)

theorem small {d b : Bool} {t : ℕ} (h : Stop (initial d b) (word (cell d b)) t) :
    ∃ n, Bad n ∧ n≤t := by
  obtain ⟨_,_,bad,_,lo⟩ := charge (d:=d) (b:=b) ((stopIff _ _ _).mp h)
  exact ⟨_,bad,lo⟩

theorem singleBit : WithTwoTapes (word false) (word true) := by
  refine ⟨code 15,?_,?_⟩
  · change (∃ t, Stop 15 (word false) t ∨ Stop 15 (word true) t) ↔ ∃ n, Bad n
    rw [←both false]
    constructor
    · rintro ⟨t,left|right⟩
      · exact ⟨false,t,(stopIff _ _ _).mp left⟩
      exact ⟨true,t,(stopIff _ _ _).mp right⟩
    rintro ⟨b,t,h⟩
    cases b
    · exact ⟨t,.inl ((stopIff _ _ _).mpr h)⟩
    exact ⟨t,.inr ((stopIff _ _ _).mpr h)⟩
  intro t h
  have w : ∃ n, Bad n ∧ n≤t := by
    rcases h with a|a
    · exact small (d:=false) (b:=false) a
    exact small (d:=false) (b:=true) a
  obtain ⟨n,h,le⟩ := w
  exact ⟨n,h,by omega⟩

/-- A disjunction of two explicit programs, both using the same tape.
Selecting just one of them uses a case distinction over unbounded time. -/
theorem oneChoice :
    ∃ b, ((∃ t, Stop (direction b) (word true) t) ↔ ∃ n, Bad n) ∧
      (∀ t, Stop (direction b) (word true) t → ∃ n, Bad n ∧ n≤t) := by
  have pay (b : Bool) (t : ℕ) (h : Stop (direction b) (word true) t) :=
    small (d:=true) (b:=b) h
  by_cases any : ∃ n, Bad n
  · obtain ⟨b,t,h⟩ := (both true).mpr any
    exact ⟨b,iff_of_true ⟨t,(stopIff (direction b) true t).mpr h⟩ any,pay b⟩
  exact ⟨false,iff_of_false (by
    rintro ⟨t,h⟩
    obtain ⟨n,hb,_⟩ := pay _ _ h
    exact any ⟨n,hb⟩) any,pay false⟩

theorem fixedInput : Plan.WithOneTape (word true) := by
  obtain ⟨b,iffH,pay⟩ := oneChoice
  refine ⟨code (direction b),iffH,?_⟩
  intro t h
  obtain ⟨n,hb,le⟩ := pay t h
  exact ⟨n,hb,by omega⟩

end TM17.Beacon.Switch
#print axioms TM17.Beacon.Switch.charge
#print axioms TM17.Beacon.Switch.both
#print axioms TM17.Beacon.Switch.singleBit
#print axioms TM17.Beacon.Switch.oneChoice
#print axioms TM17.Beacon.Switch.fixedInput
