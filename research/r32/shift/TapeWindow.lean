import TailDistance
/-! A zipper run preserving width can be replayed with extra right context. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace SesameDown.Window
variable {k : ℕ} {M : Machine k} {x y : Tape k} {n t : ℕ}
def width (x : Tape k) := x.left.length+x.right.length
def extend (x : Tape k) (l : Bits) : Tape k := {x with right := x.right ++ l}

private theorem step_static (g : finiteStep M x = some y) :
    width x ≤ width y ∧ (width x=width y → ∀ l,
      finiteStep M (extend x l) = some (extend y l)) := by
  obtain ⟨m,e,rfl⟩ := Option.map_eq_some_iff.mp g
  obtain ⟨b,d,s⟩ := m
  have eq (l : Bits) : finiteStep M (extend x l) = some (moveTape (extend x l) (b,d,s)) := by
    unfold finiteStep
    change (if x.here then (M x.s).2 else (M x.s).1).map _ = _
    rw [e]
    rfl
  simp only [eq,Option.some.injEq]
  obtain ⟨u,p,a,q⟩ := x
  cases d <;> cases p <;> cases q <;> simp [width,moveTape,extend] <;> omega

theorem static (g : Go M n x y) :
    width x ≤ width y ∧ (width x=width y → ∀ l,
      Go M n (extend x l) (extend y l)) := by
  induction n generalizing y with
  | zero =>
    cases Option.some.inj (show some x=some y from g)
    exact ⟨le_rfl,fun _ _ => rfl⟩
  | succ n ih =>
    change (iterate M x n).bind _ = _ at g
    obtain ⟨z,b,a⟩ := Option.bind_eq_some_iff.mp g
    obtain ⟨u,h⟩ := ih b
    obtain ⟨v,j⟩ := step_static a
    refine ⟨u.trans v,fun e l => ?_⟩
    have last : Go M 1 (extend z l) (extend y l) := j (by omega) l
    exact (h (by omega) l).plus last

theorem static_prefix (g : Go M n x y) (w : width x=width y) (ht : t≤n) :
    ∃ m, Go M t x m ∧ width x=width m := by
  induction n generalizing y with
  | zero =>
    have : t=0 := by omega
    subst t;exact ⟨x,rfl,rfl⟩
  | succ n ih =>
    by_cases e : t=n+1
    · subst t;exact ⟨y,g,w⟩
    change (iterate M x n).bind _ = _ at g
    obtain ⟨z,b,a⟩ := Option.bind_eq_some_iff.mp g
    have u := (static (show Go M n x z from b)).1
    have v := (step_static a).1
    exact ih b (by omega) (by omega)

theorem one_length (n : ℕ) (l : Bits) : (one n l).length=n+l.length := by
  induction n with
  | zero => simp [one,rep]
  | succ n ih =>
    change (true::one n l).length=_
    rw [List.length_cons,ih];omega

private theorem read_tail (l : Bits) (n i : ℕ) :
    (l ++ one n [])[i]?.getD false = true ↔
      (i < l.length ∧ l[i]?.getD false = true) ∨ (l.length ≤ i ∧ i < l.length+n) := by
  by_cases h : i < l.length
  · rw [List.getElem?_append_left h]
    simp [h,Nat.not_le_of_lt h]
  rw [List.getElem?_append_right (by omega)]
  simp [one,read_rep,h]
  omega

theorem tail_view (x : Tape k) (q : ℕ) :
    Tail (fun d => view (extend x (one (q+d+1) []))) ((x.right.length:ℤ)+q+1) := by
  refine ⟨fun _ => rfl,?_,?_,?_⟩
  · rw [show (x.right.length:ℤ)+q+1 = ((x.right.length+q+1:ℕ):ℤ) by omega]
    change (x.right ++ one (q+0+1) [])[x.right.length+q]?.getD false = true
    rw [read_tail];omega
  · intro d i hi
    cases i with
    | negSucc => rfl
    | ofNat n =>
      rw [show Int.ofNat n = (n:ℤ) from rfl] at hi
      cases n with
      | zero => rfl
      | succ n =>
        apply Bool.eq_iff_iff.mpr
        change (x.right ++ one (q+d+1) [])[n]?.getD false = true ↔
          (x.right ++ one (q+0+1) [])[n]?.getD false = true
        rw [read_tail,read_tail]
        by_cases z : n < x.right.length
        · simp [z,Nat.not_le_of_lt z]
        simp only [z,false_and,false_or]
        omega
  intro d i hi
  cases i with
  | negSucc => omega
  | ofNat n =>
    rw [show Int.ofNat n = (n:ℤ) from rfl] at hi ⊢
    cases n with
    | zero => omega
    | succ n =>
      change (x.right ++ one (q+d+1) [])[n]?.getD false = true ↔ _
      rw [read_tail]
      omega

theorem tail_unique {a b : ℕ → Config k} {A B : ℤ}
    (u : Tail a A) (v : Tail b B) (e : a 0=b 0) (d : ℕ) : a d=b d := by
  have eq : A=B := by
    rcases lt_trichotomy A B with l|l|l
    · have f := v.last
      rw [←e,u.more 0 B l] at f
      omega
    · exact l
    have f := u.last
    rw [e,v.more 0 A l] at f
    omega
  subst B
  apply Prod.ext
  · rw [u.state,v.state,e]
  funext i
  by_cases m : i≤A
  · rw [u.same d i m,v.same d i m,e]
  apply Bool.eq_iff_iff.mpr
  rw [u.more d i (by omega),v.more d i (by omega)]

end SesameDown.Window
#print axioms SesameDown.Window.static
#print axioms SesameDown.Window.static_prefix
#print axioms SesameDown.Window.tail_view
