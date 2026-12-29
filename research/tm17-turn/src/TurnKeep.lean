import TurnRight
/-!
At every intermediate time, including partial trial sweeps, a completed
left word remains on the left of the head. The prefix argument adapts
PhaseDeny and PhaseGuard (R87) to return the full original path too.
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace TM17.Turn.Keep
variable {M m : Machine 17} {x y z : Tape 17} {n t : ℕ}

theorem nondec (x : Tape 17) (a : Move 17) : span x ≤ span (moveTape x a) := by
  unfold moveTape
  split <;> simp only [span, List.length_cons, List.length_tail] <;> omega

theorem dropStep (g : Go M (n+1) x z) :
    ∃ y, finiteStep M x = some y ∧ Go M n y z := by
  have e (t : ℕ) : iterate M x (t+1) = (finiteStep M x).bind (fun w => iterate M w t) := by
    induction t with
    | zero =>
      change finiteStep M x = (finiteStep M x).bind (fun w => some w)
      cases finiteStep M x <;> rfl
    | succ t ih =>
      change (iterate M x (t+1)).bind (finiteStep M) =
        (finiteStep M x).bind (fun w => (iterate M w t).bind (finiteStep M))
      rw [ih]
      cases finiteStep M x <;> rfl
  unfold Go at g
  rw [e] at g
  cases h : finiteStep M x <;> rw [h] at g
  · contradiction
  exact ⟨_,rfl,g⟩

theorem fit (g : Go M n x z) : span x ≤ span z := by
  induction n generalizing x with
  | zero =>
    obtain rfl : x = z := Option.some.inj g
    exact le_rfl
  | succ n ih =>
    obtain ⟨y,h,b⟩ := dropStep g
    unfold finiteStep at h
    obtain ⟨a,_,rfl⟩ := Option.map_eq_some_iff.mp h
    exact (nondec x a).trans (ih b)

theorem move (x : Tape 17) (a : Move 17) (e : span x = span (moveTape x a)) (l : Bits) :
    moveTape (addLeft x l) a = addLeft (moveTape x a) l := by
  rcases x with ⟨s,u,b,v⟩
  rcases a with ⟨w,d,q⟩
  cases d
  · cases u
    · simp [span,moveTape] at e
    rfl
  rfl

theorem prefixLift (g : Go m t x y) (e : span x = span y)
    (l : Bits) (i : ℕ) (h : i≤t) :
    ∃ z, Go m i x z ∧ Go m i (addLeft x l) (addLeft z l) := by
  induction i generalizing t x with
  | zero => exact ⟨_,Go.refl _ _,Go.refl _ _⟩
  | succ i ih =>
    cases t with
    | zero => omega
    | succ t =>
      obtain ⟨u,b,r⟩ := dropStep g
      have a := fit (show Go m 1 x u from b)
      have c := fit r
      obtain ⟨z,r0,v⟩ := ih r (by omega) (by omega)
      have w : Go m 1 (addLeft x l) (addLeft u l) := by
        unfold finiteStep at b
        obtain ⟨op,eq,rfl⟩ := Option.map_eq_some_iff.mp b
        change (act m x.s x.here).map (moveTape (addLeft x l))=_
        change act m x.s x.here=_ at eq
        rw [eq,Option.map_some,move x op (by omega)]
      exact ⟨z,((show Go m 1 x u from b).plus r0).time (by omega),(w.plus v).time (by omega)⟩


theorem retained (hx : Zone x) (u : Bits) (i : ℕ) :
    ∃ z, run table (view (addLeft x u)) i=some (view (addLeft z u)) := by
  induction i using Nat.strong_induction_on generalizing x with
  | ind i ih =>
    obtain ⟨a,b,k,v,e,pos,g,hb⟩ := next hx
    rw [v]
    by_cases inside : i≤k
    · obtain ⟨z,_,h⟩ := prefixLift g e u i inside
      exact ⟨z,iterate_sound h⟩
    obtain ⟨z,h,r⟩ := prefixLift g e u k le_rfl
    have eq : z=b := Option.some.inj (Eq.trans (Eq.symm h) g)
    subst z
    rw [show i=k+(i-k) by omega,run_add,iterate_sound r,Option.bind_some]
    exact ih (i-k) (by omega) hb

theorem appendRep (n : ℕ) (b : Bool) (l u : Bits) :
    rep b n (l++u)=rep b n l ++ u := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons b) ih

theorem initialRight (q : ℕ) (u : Bits) :
    view (trial q u [])=view (addLeft (node q 0 [] []) u) := by
  refine Prod.ext rfl ?_
  funext i
  cases i with
  | negSucc j =>
    change (zero (q-1) (true::true::false::u))[j]?.getD false=
      ((zero (q-1) [true,true,false])++u)[j]?.getD false
    rw [←appendRep]
    rfl
  | ofNat j =>
    cases j with
    | zero => rfl
    | succ j => exact (allZero_cons allZero_nil j).symm

theorem twoSlots (p q j : ℕ)
    (h : (view (point p q [] [])).2 (.negSucc j)=true) :
    p-1 ≤ j ∧ j < p-1+2 := by
  change (rep false (p-1) (rep true 2 (zero 2 [])))[j]?.getD false=true at h
  have z : ∀ i, (zero 2 [])[i]?.getD false=false := allZero_zero 2 allZero_nil
  rw [read_rep,read_rep,z] at h
  simp only [Bool.false_eq_true, and_false, false_or, and_true, or_false] at h
  omega

theorem noMatch {p : ℕ} (hp : 2≤p) (l : Bits) (z : Tape 17) (a b : ℕ) :
    view (addLeft z (back p l)) ≠ view (point a b [] []) := by
  intro e
  have lit (d : ℕ) (hd : d≤p) :
      (view (point a b [] [])).2 (.negSucc (z.left.length+d))=true := by
    rw [←e]
    change (z.left++back p l)[z.left.length+d]?.getD false=true
    rw [List.getElem?_append_right (by omega),show z.left.length+d-z.left.length=d by omega]
    exact (read_rep true (p+1) d _).mpr (Or.inl ⟨by omega,rfl⟩)
  have h₁ := twoSlots a b _ (lit 0 (Nat.zero_le _))
  have h₂ := twoSlots a b _ (lit 2 hp)
  omega

/-- Every odd composite on the right permanently excludes *every*
canonical trial, beginning at the start of the right trial. -/
theorem rightBarrier {p q : ℕ} (hp : 2≤p) (hq : 3≤q)
    (odd : q%2=1) (bad : ¬q.Prime) (l : Bits) (i a b : ℕ) :
    run table (view (trial q (back p l) [])) i ≠ some (view (point a b [] [])) := by
  rw [initialRight]
  have start : Zone (node q 0 [] []) := .trial _ ⟨hq,odd,fun _ => bad⟩
  obtain ⟨z,g⟩ := retained start (back p l) i
  rw [g]
  exact fun e => noMatch hp l z a b (Option.some.inj e)

theorem missed {p q : ℕ} (hp : p.Prime) (hq : 3≤q)
    (odd : q%2=1) (bad : ¬q.Prime) (l : Bits) (t a b : ℕ) (ht : probe p q ≤ t) :
    run table (view (point p q l [])) t ≠ some (view (point a b [] [])) := by
  rw [show t=probe p q+(t-probe p q) by omega,run_add,
    iterate_sound (leftPrime hp (by omega : 2≤q) l []),Option.bind_some]
  exact rightBarrier hp.two_le hq odd bad l _ a b

end TM17.Turn.Keep
#print axioms TM17.Turn.Keep.retained
#print axioms TM17.Turn.Keep.rightBarrier
#print axioms TM17.Turn.Keep.missed
