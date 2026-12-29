import RelayCore
/-! A fixed table differing from Relay in at most one slot cannot
reach a standard P entry from blank A. A bounded certificate checks
the short approach. The suffix is covered by drift or a short cycle. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
namespace TM17.Static

def writeA (v : Option (Move 17)) : Machine 17 := fun s =>
  if s=0 then (v,(Relay.table s).2) else Relay.table s

def singleSlot (m : Machine 17) : Prop :=
  ∃ (q : Fin 17) (b : Bool), ∀ s c, s≠q ∨ c≠b →
    act m s c = act Relay.table s c

def zeros (l : Bits) : Bool := l.all (!·)

def ray (m : Machine 17) (x : Tape 17) : Bool :=
  x.s != 15 && !x.here &&
  match act m x.s false with
  | none => false
  | some (_,d,q) =>
    q != 15 && zeros (if d then x.right else x.left) &&
    match act m q false with
    | none => false
    | some (_,e,r) => d == e && x.s == r

def quiet (m : Machine 17) : ℕ → Tape 17 → Bool
  | 0,_ => true
  | i+1,x => x.s != 15 && match finiteStep m x with
    | none => true
    | some z => quiet m i z

def tailOK (m : Machine 17) (x : Tape 17) :=
  ray m x || (quiet m 4 x && decide (iterate m x 4 = some x))

def guard (k : ℕ) (x : Tape 17) : Bool :=
  x.s != 15 || ((k == 5 || k == 7 || k == 9 || k == 11) && !x.here &&
  (!(x.right[0]?.getD false) || (!(x.right[1]?.getD false) && !(x.right[2]?.getD false))))

def check (m : Machine 17) : ℕ → Tape 17 → Bool
  | 0,x => tailOK m x
  | i+1,x => guard (i+1) x && match finiteStep m x with
    | none => true
    | some z => check m i z

theorem checked : ∀ v : Option (Move 17), check (writeA v) 12 (vacant 0) = true := by
  have test : ∀ (b d : Bool) (q : Fin 17),
      check (writeA (some (b,d,q))) 12 (vacant 0) = true := by decide +kernel
  rintro (_|⟨b,d,q⟩)
  · rfl
  exact test b d q

variable {m : Machine 17} {x : Tape 17} {t n : ℕ} {y : Config 17}

theorem afterStep (g : run m (view x) (t+1) = some y) :
    ∃ z, finiteStep m x = some z ∧ run m (view z) t = some y := by
  rw [Nat.add_comm, run_add] at g
  cases e : finiteStep m x with
  | none =>
    have s : step m (view x) = none := by
      have h : act m x.s x.here=none := by
        simpa [finiteStep,act] using e
      unfold step
      change (act m x.s x.here).map _ = none
      rw [h]
      rfl
    change (step m (view x)).bind _ = some y at g
    rw [s] at g
    contradiction
  | some z =>
    have h := iterate_sound (M:=m) (n:=1) (x:=x) (y:=z) e
    rw [h] at g
    exact ⟨z,rfl,g⟩

theorem rayNext (a : ray m x = true) {z : Tape 17} (f : finiteStep m x = some z) :
    ray m z = true := by
  unfold ray at a
  simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at a
  obtain ⟨⟨p,b⟩,c⟩ := a
  cases u : act m x.s false with
  | none => rw [u] at c; contradiction
  | some mv =>
    obtain ⟨w,d,q⟩ := mv
    rw [u] at c
    change ((q != 15 && zeros (if d then x.right else x.left)) &&
      match act m q false with
      | none => false
      | some (_,e,r) => d == e && x.s == r) = true at c
    rw [Bool.and_eq_true, Bool.and_eq_true, bne_iff_ne] at c
    obtain ⟨⟨n,h⟩,r⟩ := c
    cases v : act m q false with
    | none => rw [v] at r;contradiction
    | some mv =>
      obtain ⟨w',e,l⟩ := mv
      rw [v] at r
      change (d == e && x.s == l) = true at r
      rw [Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at r
      obtain ⟨rfl,rfl⟩ := r
      change (act m x.s x.here).map (moveTape x) = some z at f
      rw [b,u] at f
      obtain rfl := Option.some.inj f
      cases d with
      | false =>
        cases eq : x.left with
        | nil => simp [ray,moveTape,eq,zeros,n,p,v,u]
        | cons i l =>
          simp [eq,zeros] at h
          obtain ⟨rfl,h⟩ := h
          simp [ray,moveTape,eq,zeros,n,p,v,u,h]
      | true =>
        cases eq : x.right with
        | nil => simp [ray,moveTape,eq,zeros,n,p,v,u]
        | cons i l =>
          simp [eq,zeros] at h
          obtain ⟨rfl,h⟩ := h
          simp [ray,moveTape,eq,zeros,n,p,v,u,h]

theorem raySound (a : ray m x=true) (g : run m (view x) t=some y) : y.1≠15 := by
  induction t generalizing x with
  | zero =>
    obtain rfl := Option.some.inj g
    unfold ray at a
    rw [Bool.and_eq_true,Bool.and_eq_true,bne_iff_ne] at a
    exact a.1.1
  | succ t ih =>
    obtain ⟨z,f,u⟩ := afterStep g
    exact ih (rayNext a f) u

theorem quietSound (a : quiet m n x=true) (h : t<n) (g : run m (view x) t=some y) :
    y.1≠15 := by
  induction n generalizing x t with
  | zero => omega
  | succ n ih =>
    rw [quiet,Bool.and_eq_true,bne_iff_ne] at a
    cases t with
    | zero =>
      obtain rfl := Option.some.inj g
      exact a.1
    | succ t =>
      obtain ⟨z,f,u⟩ := afterStep g
      rw [f] at a
      exact ih a.2 (by omega) u

theorem tailSound (a : tailOK m x=true) (g : run m (view x) t=some y) : y.1≠15 := by
  rw [tailOK,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at a
  rcases a with h|⟨h,e⟩
  · exact raySound h g
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases tiny : t<4
    · exact quietSound h tiny g
    rw [show t=4+(t-4) by omega,run_add,iterate_sound e] at g
    exact ih (t-4) (by omega) g

def restriction (n t : ℕ) (y : Config 17) : Prop :=
  (n-t=5 ∨ n-t=7 ∨ n-t=9 ∨ n-t=11) ∧
    y.2 0=false ∧ (y.2 1=false ∨ (y.2 2=false ∧ y.2 3=false))

theorem checkSound (a : check m n x=true) (g : run m (view x) t=some y) (p : y.1=15) :
    restriction n t y := by
  induction n generalizing x t with
  | zero => exact (tailSound a g p).elim
  | succ n ih =>
    rw [check,Bool.and_eq_true] at a
    cases t with
    | zero =>
      obtain rfl := Option.some.inj g
      change x.s=15 at p
      have key := a.1
      simp only [guard,p,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,
        Bool.or_eq_true,beq_iff_eq,Bool.not_eq_true'] at key
      unfold restriction
      exact ⟨by rcases key.1.1 with (h|h)|h <;> omega, key.1.2,key.2⟩
    | succ t =>
      obtain ⟨z,f,u⟩ := afterStep g
      rw [f] at a
      unfold restriction
      rw [Nat.succ_sub_succ_eq_sub]
      exact ih a.2 u

end TM17.Static

namespace TM17.Static
variable {m : Machine 17} {t : ℕ} {y : Config 17}

theorem sameOR (d : singleSlot m) :
    act m 0 false = some (true,true,0) ∨ m=writeA (act m 0 false) := by
  obtain ⟨q,b,e⟩ := d
  by_cases s : q=0
  · subst q
    cases b with
    | true => exact .inl (e 0 false (.inr (by decide)))
    | false =>
      right
      funext i
      unfold writeA
      by_cases z : i=0
      · subst i
        rw [ite_eq_left rfl]
        exact Prod.ext rfl (e 0 true (.inr (by decide)))
      rw [ite_eq_right z]
      exact Prod.ext (e i false (.inl z)) (e i true (.inl z))
  exact .inl (e 0 false (.inl (Ne.symm s)))

theorem visits (d : singleSlot m) (g : run m (blank 0) t = some y) (p : y.1=15) :
    (t=1 ∨ t=3 ∨ t=5 ∨ t=7) ∧
    y.2 0=false ∧ (y.2 1=false ∨ (y.2 2=false ∧ y.2 3=false)) := by
  rw [←view_vacant] at g
  rcases sameOR d with h|h
  · have r : ray m (vacant 0) = true := by
      simp [ray,vacant,h,zeros]
    exact (raySound r g p).elim
  have key : check m 12 (vacant 0) = true := h.symm ▸ checked (act m 0 false)
  obtain ⟨a,b⟩ := checkSound key g p
  exact ⟨by omega,b⟩

theorem noPair (d : singleSlot m) (t p q : ℕ) (l r : Bits) :
    run m (blank 0) t ≠ some (view (Relay.pair p q l r)) := by
  intro g
  have h := (visits d g rfl).2.1
  exact (by decide : true≠false) h

theorem noFront (d : singleSlot m) (t p q : ℕ) (l r : Bits) :
    run m (blank 0) t ≠ some (view (L 15 (false::l) (one (p+1) (false::one (q+1) r)))) := by
  intro g
  rcases (visits d g rfl).2.2 with a|b
  · exact (by decide : true≠false) a
  cases p with
  | zero => exact (by decide : true≠false) b.2
  | succ p => exact (by decide : true≠false) b.1

end TM17.Static
#print axioms TM17.Static.checked
#print axioms TM17.Static.visits
#print axioms TM17.Static.noPair
#print axioms TM17.Static.noFront

namespace TM17.Static

/-- Exact sharpness for reaching an entry, without preserving the search. -/
def twoEdits : Machine 17 := fun q =>
  if q=0 then (some (true,true,14),(Relay.table q).2)
  else if q=3 then (some (true,true,0),(Relay.table q).2)
  else Relay.table q

theorem edits : ∀ (s : Fin 17) (b : Bool),
    act twoEdits s b ≠ act Relay.table s b ↔ (s=0 ∨ s=3) ∧ b=false := by
  decide +kernel

def empty (n : ℕ) := R (k:=17) 0 (zero n []) (zero 6 [])
theorem emptyView (n : ℕ) : view (empty n) = blank 0 := by
  refine Prod.ext rfl ?_
  funext i
  cases i with
  | negSucc j => exact allZero_zero n allZero_nil j
  | ofNat j =>
    cases j with
    | zero => rfl
    | succ j => exact allZero_zero 5 allZero_nil j

theorem firstEntry : run twoEdits (blank 0) 37 = some (view (Relay.pair 2 2 [] [])) := by
  rw [←emptyView 5]
  exact iterate_sound (show Go twoEdits 37 (empty 5) (Relay.pair 2 2 [] []) from rfl)

theorem following : run twoEdits (blank 0) 53 = some (view (Relay.pair 1 4 [] [])) := by
  rw [←emptyView 6]
  exact iterate_sound (show Go twoEdits 53 (empty 6) (Relay.pair 1 4 [] []) from rfl)

def solid (k : ℕ) := L (k:=17) 15 [] (one (k+3) [false,false])

theorem joined : run twoEdits (blank 0) 78 = some (view (solid 6)) := by
  rw [←emptyView 6]
  exact iterate_sound (show Go twoEdits 78 (empty 6) (solid 6) from rfl)

theorem grow (k : ℕ) : Go twoEdits (2*k+13) (solid k) (solid (k+1)) := by
  let x : Bits := [false]
  let y : Bits := [false,false]
  have pre : Go twoEdits 6 (solid k) (R 2 (one 4 x) (one k y)) := rfl
  have scan := Go.sweepR (show act twoEdits 2 true=some (true,true,2) from rfl)
    k (one 4 x) y
  rw [rep_add] at scan
  have turn : Go twoEdits 4 (R 2 (one (k+4) x) y)
      (L 15 (one (k+3) x) (true::y)) := rfl
  have back := Go.sweepL (show act twoEdits 15 true=some (true,false,15) from rfl)
    (k+3) x (true::y)
  rw [rep_push] at back
  exact (((pre.plus scan).plus turn).plus back).time (by omega)

def moment : ℕ → ℕ
  | 0 => 78
  | k+1 => moment k+(2*(6+k)+13)

theorem growing (k : ℕ) : run twoEdits (blank 0) (moment k) = some (view (solid (6+k))) := by
  induction k with
  | zero => exact joined
  | succ k ih =>
    rw [moment,run_add,ih]
    exact iterate_sound (grow (6+k))

end TM17.Static
#print axioms TM17.Static.edits
#print axioms TM17.Static.firstEntry
#print axioms TM17.Static.following
#print axioms TM17.Static.growing
