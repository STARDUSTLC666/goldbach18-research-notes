import Cutoff16
/-! The public 16-state condition, with and without a prefix constraint.
No public solution is claimed. -/
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 22000000
namespace FlipBound.Web
open ZeroStart

/-- Public goal as printed by L-goldbach-tm-goldbach16-blank-search. -/
def Public : Prop :=
    let Config := Fin 16 × (ℤ → Bool)
    let Move := Bool × Bool × Fin 16
    let Row := Option Move × Option Move
    let bad := fun (n : ℕ) =>
      4 ≤ n ∧ Even n ∧
        ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p + q ≠ n
    ∃ M : Fin 16 → Row,
      let step := fun (c : Config) =>
        let row := M c.1
        ((if c.2 0 then row.2 else row.1)).map fun (bit, right, q) =>
          let displacement : ℤ := if right then 1 else -1
          (q, fun i =>
            let j := i + displacement
            if j = 0 then bit else c.2 j)
      let initial : Config := (0, fun _ => false)
      let run := fun (t : ℕ) =>
        Nat.rec (motive := fun _ => Option Config) (some initial)
          (fun _ previous => previous.bind step) t
      let haltAt := fun (t : ℕ) =>
        ∃ c : Config, run t = some c ∧ step c = none
      ((∃ t : ℕ, haltAt t) ↔ (∃ n : ℕ, bad n)) ∧
      (∀ t : ℕ, haltAt t → ∃ n : ℕ, bad n ∧ n ≤ 2 * t + 4)

abbrev Config := Fin 16 × (ℤ → Bool)
abbrev Row := Option (Instr (Fin 16)) × Option (Instr (Fin 16))
abbrev Table := Fin 16 → Row
def rules (m : Table) : Machine 16 := fun u b => if b then (m u).2 else (m u).1
def blank : Config := (0,fun _ => false)
def step (m : Table) (x : Config) : Option Config :=
  (rules m x.1 (x.2 0)).map fun (w,d,q) =>
    let shift : ℤ := if d then 1 else -1
    (q,fun i =>
      let j := i+shift
      if j=0 then w else x.2 j)
def Valid (m : Table) :=
  ((∃ t, Stops (step m) blank t) ↔ ∃ n,BadEven n) ∧
    (∀ t, Stops (step m) blank t → ∃ n,BadEven n ∧ n≤2*t+4)
theorem same : Public ↔ ∃ m, Valid m := Iff.rfl

def Strong : Prop := ∀ n : ℕ, 4≤n → Even n → ∃ p q : ℕ,p.Prime ∧ q.Prime ∧ p+q=n
def Restricted (k : ℕ) := ∃ m, Valid m ∧ follows (rules m) (seed 0) 17 k=true
theorem strongIff : Strong ↔ ¬∃ n,BadEven n := by
  constructor
  · rintro h ⟨n,a,b,c⟩
    obtain ⟨p,q,u,v,w⟩ := h n a b
    exact c p q u v w
  · intro h n a b
    by_contra neg
    apply h
    exact ⟨n,a,b,fun p q u v w => neg ⟨p,q,u,v,w⟩⟩

theorem noStops (m : Table) (defined : ¬∃ u b, rules m u b=none) (t : ℕ) :
    ¬ Stops (step m) blank t := by
  rintro ⟨c,_,halt⟩
  apply defined
  exact ⟨c.1,c.2 0,by simpa [step] using halt⟩

theorem forced (m : Table) (h : Valid m) (e : follows (rules m) (seed 0) 17 121=true) :
    Strong := by
  have all : ¬∃ u b, rules m u b=none := fun missing => no121 ⟨_,0,e,missing⟩
  rw [strongIff,←h.1]
  rintro ⟨t,s⟩
  exact noStops m all t s

def filled : Table := fun u => (total16 u false,total16 u true)
theorem acts : rules filled=total16 := by
  funext u b
  cases b <;> rfl

/-- Only the restriction on the writes and directions is new. -/
theorem iffStrong (k : ℕ) (lo : 121 ≤ k) (hi : k ≤ 126) : Restricted k ↔ Strong := by
  constructor
  · rintro ⟨m,v,e⟩
    exact forced m v (shorten _ _ _ _ _ lo e)
  · intro h
    have d : ¬∃ u b,rules filled u b=none := by
      rw [acts]
      rintro ⟨u,b,e⟩
      have a := complete16 u b
      rw [e] at a
      contradiction
    have no := noStops filled d
    refine ⟨filled,⟨?_,fun t a => (no t a).elim⟩,?_⟩
    · exact iff_of_false (fun ⟨t,a⟩ => no t a) (strongIff.mp h)
    · rw [acts]
      exact shorten _ _ _ _ _ hi prefix126

/-- Finite arithmetic certificate reused from R99 Prune. -/
/- Packed candidates, one byte for each of the 445 tested even integers. -/
def witness : ℕ := 90894565165170565837142702200710079760946636950632542086342577302868897484912066272640662168352476198244001636056504398443676392425479442124492545403879403912857976536440823835452947396129469469392629326658679725791056983932438887191291919020923445627071112476622134286451772323162936319955949026091289855014139197536458271519767288547563647170773235396952574504010265281069245694547043684432773545569007587181080305387456456020591292805445168325014794615648519922039799017630786892179382234611005220915396142325244771149251360475015891533091992813190470162247794425273099680195250289986412361437123999348391910897853197789464795071879089742543043108111185891310369969974521281781975455539771367508127490892827296557369751527674155133815569326127752256654026209335642420182821030532125395211003887003409839836135026226774839774891291619566201669386185264357627578023729177044333246523819715610278218243539489814234839311293099676908947457784783138782466066575283563843371395214076659749533853197785617242440480309585599144749886948922205820794438308016558946952335786754

def first (k : ℕ) : ℕ := (witness >>> (8*k)) % 256

def checkPrime (n : ℕ) : Bool :=
  decide (2 ≤ n ∧ n ≤ 892) &&
  (List.range 28).all (fun d => (n == d+2) || n % (d+2) != 0)

theorem prime_ok {n : ℕ} (h : checkPrime n) : n.Prime := by
  simp only [checkPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h
  obtain ⟨⟨lo,hi⟩,test⟩ := h
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨lo, ?_⟩
  intro d hd dl div
  have ds := Nat.le_sqrt.mp dl
  have bound : d < 30 := by
    by_contra ge
    have b := Nat.mul_le_mul (show 30 ≤ d by omega) (show 30 ≤ d by omega)
    omega
  have a := test (d-2) (by omega)
  rw [show d-2+2=d by omega] at a
  rcases a with rfl|e
  · have b := Nat.mul_le_mul_right n lo
    omega
  · exact e (Nat.mod_eq_zero_of_dvd div)

theorem smallPairs : ∀ k : Fin 445,
    (checkPrime (first k.val) && checkPrime (2*k.val+4-first k.val)) = true := by
  decide +kernel

theorem large {n : ℕ} (h : BadEven n) : 892 < n := by
  rcases h with ⟨lo,⟨a,rfl⟩,no⟩
  by_contra le
  have v := smallPairs ⟨a-2,by omega⟩
  rw [Bool.and_eq_true] at v
  have hp := prime_ok v.1
  have hq := prime_ok v.2
  change (first (a-2)).Prime at hp
  change (2*(a-2)+4-first (a-2)).Prime at hq
  rw [show 2*(a-2)+4=a+a by omega] at hq
  have := hq.two_le
  exact no _ _ hp hq (by omega)

theorem live (m : Table) (v : Valid m) (t : ℕ) (early : t<121)
    (x : Config) (h : iter (step m) blank t=some x) : (rules m x.1 (x.2 0)).isSome=true := by
  cases e : rules m x.1 (x.2 0) with
  | some a => rfl
  | none =>
    have halt : Stops (step m) blank t := ⟨x,h,by rw [step,e]; rfl⟩
    obtain ⟨n,b,u⟩ := v.2 t halt
    have l := large b
    omega

def view (x : Zipper (Fin 16)) : Config := (x.state,cells x.back x.fore)
theorem headRead (x : Zipper (Fin 16)) : (view x).2 0=front x.fore :=
  List.headD_eq_getD.symm

theorem stepView (m : Table) (x : Zipper (Fin 16)) :
    step m (view x)=(tick (rules m) x).map view := by
  rcases x with ⟨s,l,r⟩
  have center : cells l r 0=front r := List.headD_eq_getD.symm
  simp only [view, step, center, tick]
  cases rules m s (front r) with
  | none => rfl
  | some a =>
    rcases a with ⟨w,d,q⟩
    cases d
    · exact congrArg some (Prod.ext rfl (funext (fun i => (move_l l r w i).symm)))
    · exact congrArg some (Prod.ext rfl (funext (fun i => (move_r l r w i).symm)))

def Difference (m : Table) :=
  ∃ t<121, ∃ x w d q, iter (step m) blank t=some x ∧
    rules m x.1 (x.2 0)=some (w,d,q) ∧
    (w≠writeBit (17+t) ∨ d≠direction (17+t))

theorem agree (m : Table) (v : Valid m) (h : ¬Difference m) (k t : ℕ)
    (x : Zipper (Fin 16)) (len : t+k=121)
    (atX : iter (step m) blank t=some (view x)) :
    follows (rules m) x (17+t) k=true := by
  induction k generalizing t x with
  | zero => rfl
  | succ k ih =>
    have lt : t<121 := by omega
    have l := live m v t lt _ atX
    rw [headRead] at l
    cases e : rules m x.state (front x.fore) with
    | none =>
      change (rules m x.state (front x.fore)).isSome=true at l
      rw [e] at l
      contradiction
    | some a =>
      obtain ⟨w,d,q⟩ := a
      have good : w=writeBit (17+t) ∧ d=direction (17+t) := by
        by_contra! ne
        apply h
        refine ⟨t,lt,view x,w,d,q,atX,?_,?_⟩
        · rw [headRead]; exact e
        · by_cases r : w=writeBit (17+t)
          · exact Or.inr (ne r)
          · exact Or.inl r
      have go : iter (step m) (view x) 1=some (view (swing x.back x.fore (w,d,q))) := by
        change step m (view x)=_
        rw [stepView,tick,e];rfl
      have rest := ih (t+1) _ (by omega) (followed atX go)
      rw [follows,e]
      simp only [Bool.and_eq_true,beq_iff_eq]
      exact ⟨good,rest⟩

theorem divergence (m : Table) (v : Valid m) (hole : ∃ u b,rules m u b=none) :
    Difference m := by
  by_contra h
  have start : view (seed 0)=blank := by
    refine Prod.ext rfl (funext fun i => ?_)
    cases i <;> rfl
  exact no121 ⟨_,0,agree m v h 121 0 (seed 0) rfl (by rw [start]; rfl),hole⟩

theorem dichotomy (m : Table) (v : Valid m) : Difference m ∨ Strong := by
  by_cases hole : ∃ u b,rules m u b=none
  · exact Or.inl (divergence m v hole)
  · right
    rw [strongIff,←v.1]
    rintro ⟨t,h⟩
    exact noStops m hole t h
end FlipBound.Web
#print axioms FlipBound.Web.same
#print axioms FlipBound.Web.iffStrong
#print axioms FlipBound.Web.divergence
#print axioms FlipBound.Web.dichotomy
