import ColorWire
/-! R82. Two exits for one binary table. D reads 0 on a prime and 1 otherwise.
The non-halting exit carries a divisor offset to the next gap, including at
the end of the tape. Only the D row changes between the two machines. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace TM17.Gap11
open ColorCore
open Split (testTime mark Marker)

def code : Code := ⟨true,true,true,false,false,false⟩
def exitRow (wantPrime : Bool) : Row 11 :=
  if wantPrime then (none,some (true,true,0)) else (some (true,true,7),none)
def machine (b : Bool) := wire code (exitRow b)

/-- Offsets of the ones are n₁, n₁+1+n₂, ... . Each length is at least two. -/
def cells : List ℕ → Bits
  | [] => []
  | n::ns => zero (n-1) (true::false::cells ns)

def entry (s : Fin 11) (l : Bits) (ns : List ℕ) : Tape 11 :=
  R s l (false::cells ns)
def input (ns : List ℕ) := view (entry 0 [false] ns)
def single (n : ℕ) : Config 11 := (0,fun i : ℤ => decide (i = (n : ℤ)))

def Ready (b : Bool) (s : Fin 11) := act (machine b) s false = some (true,true,7)
def HaltAt (b : Bool) (x : Config 11) (t : ℕ) :=
  ∃ y, run (machine b) x t=some y ∧ step (machine b) y=none

variable {n t u : ℕ} {s : Fin 11} {b : Bool} {x y : Tape 11}

theorem initial (b : Bool) : Ready b 0 := rfl

theorem view_single (hn : 2 ≤ n) : input [n] = single n := by
  apply Prod.ext
  · rfl
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [single,decide_eq_true_eq]
  cases i with
  | negSucc j =>
    have h : (input [n]).2 (.negSucc j) = false := allZero_cons allZero_nil j
    rw [h]
    exact iff_of_false (by decide) (by omega)
  | ofNat i =>
    rw [show Int.ofNat i = (i : ℤ) from rfl]
    cases i with
    | zero => exact iff_of_false (by change false = true → False; decide) (by omega)
    | succ j =>
      change (rep false (n-1) (rep true 1 (rep false 1 [])))[j]?.getD false = true ↔ _
      simp [read_rep]
      omega

theorem launch (hs : Ready b s) (hn : 2≤n) (a : ℕ) (l : Bits) (ns : List ℕ) :
    Go (machine b) (n+1) (entry s (one a (false::l)) (n::ns))
      (trial code tags (n-2) a l (cells ns)) := by
  obtain ⟨e,rfl⟩ : ∃ e,n=e+2 := ⟨n-2,by omega⟩
  let v := false::cells ns
  let base := one a (false::l)
  have start := (Go.stepR hs base (zero (e+1) (true::v))).plus
    (Go.stepR (show act (machine b) 7 false = some (true,true,10) from rfl)
      (true::base) (zero e (true::v)))
  have scan := Go.sweepR (show act (machine b) 10 false = some (false,true,10) from rfl)
    e (true::true::base) (true::v)
  have last := Go.stepR (show act (machine b) 10 true = some (false,true,1) from rfl)
    (zero e (true::true::base)) v
  exact ((start.plus scan).plus last).time (by omega)


/-- Greatest divisor minus one, with a bound on the search. -/
def residue (N : ℕ) : ℕ → ℕ
  | 0 => 0
  | e+1 => if e+2 ∣ N then e+1 else residue N e

theorem residue_eq {N e v : ℕ}
    (h : v+1 ∣ N ∧ v≤e ∧ ∀ d, v+1<d → d≤e+1 → ¬d ∣ N) : residue N e=v := by
  obtain ⟨dv,le,top⟩ := h
  induction e with
  | zero => rw [residue]; omega
  | succ e ih =>
    rw [residue]
    by_cases edge : v=e+1
    · subst v
      exact ite_eq_left dv
    rw [ite_eq_right (top (e+2) (by omega) (by omega))]
    exact ih (by omega) (fun d h₁ h₂ => top d h₁ (by omega))

def carry (n a : ℕ) := residue (n+a) (n-2)
def cost (n a : ℕ) := n+1+Split.trialCost (n-2) a

theorem block (hs : Ready b s) (hn : 2≤n) (a : ℕ) (l : Bits) (ns : List ℕ) :
    Go (machine b) (cost n a) (entry s (one a (false::l)) (n::ns))
      (gate code tags (n+a) (carry n a) l (cells ns)) := by
  obtain ⟨v,h,path⟩ := bounded (wire_rules code (exitRow b)) (n-2) a (n+a)
    (by omega) l (cells ns)
  unfold carry
  rw [residue_eq h]
  exact (launch hs hn a l ns).plus path

theorem carry_zero (hn : 2 ≤ n) : carry n 0=0 ↔ n.Prime := by
  have h := (wire_run hn code (exitRow true) [] []).1
  have d := h.proper
  have e : carry n 0 = mark n :=
    residue_eq ⟨h.divisor, by omega, fun k l u => h.maximal k l (by omega)⟩
  rw [e,h.zero]


def close (b : Bool) (v : ℕ) : Bool := (v==0) == b
def Event (b : Bool) (a : ℕ) : List ℕ → ℕ → Prop
  | [], _ => False
  | n::ns, t =>
    let v := carry n a
    if close b v then t=cost n a
    else ∃ j, t=cost n a+v+j ∧ Event b v ns j

theorem stop {v : ℕ} (h : close b v=true) (N : ℕ) (l r : Bits) :
    step (machine b) (view (gate code tags N v l r))=none := by
  cases b <;> cases v <;> first | rfl | contradiction

theorem again {v : ℕ} (h : close b v≠true) (N : ℕ) (l : Bits) (ns : List ℕ) :
    ∃ s', Ready b s' ∧ Go (machine b) v (gate code tags N v l (cells ns))
      (entry s' (one v (false::one (N-v) (false::l))) ns) := by
  cases b with
  | false =>
    cases v with
    | zero => exact ⟨2,rfl,rfl⟩
    | succ v => exact (h rfl).elim
  | true =>
    cases v with
    | zero => exact (h rfl).elim
    | succ v =>
      let u := false::one (N-(v+1)) (false::l)
      let z := false::cells ns
      have first := Go.stepR
        (show act (machine true) 2 true=some (true,true,0) from rfl) u (one v z)
      have scan := Go.sweepR
        (show act (machine true) 0 true=some (true,true,0) from rfl) v (true::u) z
      rw [rep_push] at scan
      exact ⟨0,rfl,(first.plus scan).time (by omega)⟩

theorem followed (g : Go (machine b) u x y) :
    HaltAt b (view x) t ↔ ∃ j, t=u+j ∧ HaltAt b (view y) j := by
  have eq (j : ℕ) : HaltAt b (view x) (u+j) ↔ HaltAt b (view y) j := by
    unfold HaltAt
    rw [run_add,iterate_sound g,Option.bind_some]
  constructor
  · intro h
    have le : u≤t := by
      by_contra! lt
      obtain ⟨z,path,dead⟩ := h
      have c := iterate_sound g
      rw [show u=t+(1+(u-t-1)) by omega,run_add,path,Option.bind_some,run_add] at c
      change (step (machine b) z).bind _=some _ at c
      rw [dead] at c
      contradiction
    exact ⟨t-u,by omega,(eq _).mp (by rwa [show u+(t-u)=t by omega])⟩
  rintro ⟨j,rfl,h⟩
  exact (eq _).mpr h

theorem immediate (d : step (machine b) (view y)=none) :
    HaltAt b (view y) t ↔ t=0 := by
  constructor
  · rintro ⟨z,path,_⟩
    cases t with
    | zero => rfl
    | succ t =>
      rw [Nat.add_comm,run_add] at path
      change (step (machine b) (view y)).bind _=some _ at path
      rw [d] at path
      contradiction
  rintro rfl
  exact ⟨_,rfl,d⟩


theorem exhausted (hs : Ready b s) (l : Bits) (t : ℕ) :
    ¬HaltAt b (view (entry s l [])) t := by
  have start : Go (machine b) 2 (entry s l []) (R 10 (true::true::l) []) :=
    (Go.stepR hs l []).plus (Go.stepR
      (show act (machine b) 7 false = some (true,true,10) from rfl) (true::l) [])
  rw [followed start]
  rintro ⟨j,_,z,atZ,dead⟩
  have ray (u : ℕ) : Go (machine b) u (R 10 (true::true::l) [])
      (R 10 (zero u (true::true::l)) []) := by
    induction u with
    | zero => rfl
    | succ u ih => exact ih.plus (by unfold Go; rfl)
  have p := iterate_sound (ray (j+1))
  change (run (machine b) _ j).bind _=some _ at p
  rw [atZ,Option.bind_some,dead] at p
  contradiction

theorem evaluate (hs : Ready b s) (a : ℕ) (l : Bits) {ns : List ℕ}
    (valid : ∀ n ∈ ns, 2 ≤ n) (t : ℕ) :
    HaltAt b (view (entry s (one a (false::l)) ns)) t ↔ Event b a ns t := by
  induction ns generalizing a l s t with
  | nil => exact iff_of_false (exhausted hs _ _) id
  | cons n ns ih =>
    simp only [List.forall_mem_cons] at valid
    have go := block hs valid.1 a l ns
    rw [Event]
    by_cases hit : close b (carry n a)=true
    · rw [ite_eq_left hit,followed go]
      simp only [immediate (stop hit (n+a) l (cells ns))]
      simp
    rw [ite_eq_right hit]
    obtain ⟨s',h,g⟩ := again hit (n+a) l ns
    rw [followed (go.plus g)]
    simp only [ih h _ _ valid.2]

theorem exact_time (b : Bool) {ns : List ℕ} (valid : ∀ n ∈ ns, 2 ≤ n) (t : ℕ) :
    HaltAt b (input ns) t ↔ Event b 0 ns t :=
  evaluate (initial b) 0 [] valid t

theorem single_time (b : Bool) (hn : 2 ≤ n) (t : ℕ) :
    HaltAt b (single n) t ↔ (n.Prime ↔ b=true) ∧ t=n+1+testTime n := by
  rw [←view_single hn,exact_time b (by simpa using hn : ∀ k ∈ [n], 2≤k)]
  have h := carry_zero hn
  cases b <;> by_cases z : carry n 0=0 <;>
    simp [Event,close,cost,testTime,←h,z]

theorem prime_iff (hn : 2 ≤ n) :
    (∃ t, HaltAt true (single n) t) ↔ n.Prime := by
  simp [single_time true hn]

theorem composite_iff (hn : 2 ≤ n) :
    (∃ t, HaltAt false (single n) t) ↔ ¬n.Prime := by
  simp [single_time false hn]

end TM17.Gap11
#print axioms TM17.Gap11.exact_time
#print axioms TM17.Gap11.single_time
#print axioms TM17.Gap11.prime_iff
#print axioms TM17.Gap11.composite_iff
