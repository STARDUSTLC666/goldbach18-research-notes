import BootA
import BootB
import BootC
/-! Exactly nine patterns of shortest gates. In all cases an actual
stop occurs by 159 if it occurs at all. The row (4,4) is unreachable. -/
set_option autoImplicit false
set_option maxHeartbeats 22000000
set_option maxRecDepth 25000
namespace TM19.Gate
open ZeroStart S

/-- Any table that preserves all old slots but Q1 has two fresh,
distinct states whenever it executes this fast test. -/
theorem outside {σ : Type} (g : Rules σ) (old : σ → Prop)
    (q x y r : σ) (a b : Bool)
    (closed : ∀ j, old j → ∀ v, j≠q ∨ v=false →
      ∃ w d z, g j v=some (w,d,z) ∧ old z)
    (go : g q true=some (a,true,x)) (next : g x true=some (b,true,y))
    (hole : g y false=none) (back : g y true=some (true,false,r)) :
    ¬old x ∧ ¬old y ∧ x≠y := by
  have ny : ¬old y := by
    intro hy
    obtain ⟨_,_,_,e,_⟩ := closed y hy false (Or.inr rfl)
    rw [hole] at e
    contradiction
  have ne : x≠y := by
    intro e
    rw [e,back] at next
    simp at next
  refine ⟨?_,ny,ne⟩
  intro hx
  have xq : x≠q := by
    intro e
    rw [e,go] at next
    exact ne (congrArg (fun z : Instr σ => z.2.2) (Option.some.inj next))
  obtain ⟨_,_,z,a0,hz⟩ := closed x hx true (Or.inl xq)
  rw [next] at a0
  have eq : y=z := congrArg (fun z : Instr σ => z.2.2) (Option.some.inj a0)
  exact ny (eq.symm ▸ hz)

def seed44 : Zipper S := ⟨M,[true,true],[true,false,true,true,true]⟩

def active (g : Rules S) :=
  (iter (tick g) seed44 162).map Zipper.state=some M

theorem nine {a b : Bool} {r s : S} {x z u : Slot} (h : short a b r s x z u)
    (q : S) : Bound (table a b r x z u) q ∧ active (table a b r x z u) := by
  obtain ⟨s0,r0⟩ := narrow h
  rcases s0 with rfl | rfl | rfl <;> rcases r0 with rfl | rfl <;>
    cases a <;> cases b <;> simp [short,table] at h
  all_goals
    obtain ⟨_,_⟩ := h
    subst_vars
    first
    | exact ⟨all0 _ _ q,rfl⟩
    | exact ⟨all1 _ q,rfl⟩
    | exact ⟨all2 _ _ q,rfl⟩
    | exact ⟨all3 _ q,rfl⟩
    | exact ⟨all4 _ _ q,rfl⟩
    | exact ⟨all5 _ q,rfl⟩
    | exact ⟨all6 _ q,rfl⟩
    | exact ⟨all7 _ q,rfl⟩
    | exact ⟨all8 _ q,rfl⟩
    | contradiction

abbrev Frame := S × (ℤ → Bool)
def view (x : Zipper S) : Frame := (x.state,cells x.back x.fore)
def step (prog : Rules S) (x : Frame) : Option Frame :=
  (prog x.1 (x.2 0)).map fun (w,d,q) =>
    let shift : Int := if d then 1 else -1
    (q, fun i =>
      let j := i + shift
      if j=0 then w else x.2 j)

theorem stepView (prog : Rules S) (x : Zipper S) :
    step prog (view x) = (tick prog x).map view := by
  rcases x with ⟨s,l,r⟩
  have center : cells l r 0 = front r := List.headD_eq_getD.symm
  simp only [view, step, center, tick]
  cases prog s (front r) with
  | none => rfl
  | some a =>
    rcases a with ⟨w,d,q⟩
    cases d
    · exact congrArg some (Prod.ext rfl (funext (fun i => (move_l l r w i).symm)))
    · exact congrArg some (Prod.ext rfl (funext (fun i => (move_r l r w i).symm)))

theorem iterView (g : Rules S) (y : Zipper S) (t : ℕ) :
    iter (step g) (view y) t = (iter (tick g) y t).map view := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (iter _ _ t).bind _=((iter _ _ t).bind _).map view
    rw [ih]
    cases iter (tick g) y t with
    | none => rfl
    | some z => exact stepView g z

def blank (q : S) : Frame := (q,fun _ => false)
theorem blankView (q : S) : view (seed q)=blank q := by
  refine Prod.ext rfl (funext fun i => ?_)
  cases i <;> rfl

variable {a b : Bool} {r s : S} {x z u : Slot}

theorem early (h : short a b r s x z u) (q : S) (n : ℕ)
    (stop : Stops (step (table a b r x z u)) (blank q) n) : n ≤ 159 := by
  obtain ⟨y,p,f⟩ := stop
  by_contra! long
  rw [←blankView,iterView] at p
  obtain ⟨w,e,rfl⟩ := Option.map_eq_some_iff.mp p
  have m := (nine h q).1 n long w e
  rw [stepView,Option.map_eq_none_iff] at f
  exact m.2 f

theorem impossible44 (h : short a b r s x z u) (q : S) (n : ℕ) :
    iter (step (table a b r x z u)) (blank q) n ≠ some (view seed44) := by
  intro e
  obtain ⟨bound,grow⟩ := nine h q
  obtain ⟨w,hit,wM⟩ := Option.map_eq_some_iff.mp grow
  have later : iter (step (table a b r x z u)) (view seed44) 162 = some (view w) := by
    rw [iterView,hit]
    rfl
  have v := followed e later
  rw [←blankView,iterView] at v
  obtain ⟨y,run,eq⟩ := Option.map_eq_some_iff.mp v
  have m := (bound (n+162) (by omega) y run).1
  exact m ((congrArg Prod.fst eq).trans wM)

def attained := g4 (some (true,true,Z)) (some (true,true,D))

theorem gatesAt : short false true Z B (some (true,true,Z)) (some (true,true,D))
    (some (true,false,B)) := ⟨rfl,rfl⟩

theorem sharp : Stops (step attained) (blank X) 159 := by
  have a : ((iter (tick attained) (seed X) 159).map fun y =>
      (tick attained y).isNone) = some true := rfl
  obtain ⟨y,e,f⟩ := Option.map_eq_some_iff.mp a
  refine ⟨view y,by rw [←blankView,iterView,e]; rfl,?_⟩
  rw [stepView,Option.map_eq_none_iff]
  exact Option.isNone_iff_eq_none.mp f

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


theorem blocked (h : short a b r s x z u) (q : S)
    (time : ∀ t, Stops (step (table a b r x z u)) (blank q) t →
      ∃ n, BadEven n ∧ n ≤ 2*t+4) :
    ¬∃ t, Stops (step (table a b r x z u)) (blank q) t := by
  rintro ⟨t,halt⟩
  obtain ⟨n,bad,le⟩ := time t halt
  have := large bad
  have := early h q t halt
  omega
end TM19.Gate
#print axioms TM19.Gate.outside
#print axioms TM19.Gate.early
#print axioms TM19.Gate.impossible44
#print axioms TM19.Gate.sharp
#print axioms TM19.Gate.blocked
