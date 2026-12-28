import StrideDecision
/-! A checked path remembers all positions except its final position.
An unbounded certificate consists of paths with strictly positive lengths.
All observation times refer to ordinary transitions. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace TM17.Stride.Birth
open Dual (Slot signal terminal pair' counter gate)

def clear (x : Config 17) : Bool :=
  if x.1 == 9 then
    x.2 0 || x.2 (-1) || x.2 (-2) || !x.2 (-3) || !x.2 (-4) || !x.2 (-5) || !x.2 (-6) ||
    !(x.2 (-7) || x.2 (-8)) || !(x.2 (-9) || x.2 (-10)) ||
    !(x.2 (-11) || x.2 (-12)) || (x.2 (-7) && !(x.2 (-13) || x.2 (-14))) ||
    (x.2 (-7) && x.2 (-9) && !(x.2 (-15) || x.2 (-16)))
  else if x.1 == 4 then
    !x.2 0 || !x.2 (-1) || x.2 1 || !x.2 2 || !x.2 3 || !x.2 4 || !x.2 5 ||
    !x.2 6 || !x.2 7
  else true

def Clean (x : Config 17) : Prop := clear x=true ∨
  (x.1=9 ∧ ∀ i j : ℕ, 3≤i → i≤j → x.2 (-(j:ℤ))=true → x.2 (-(i:ℤ))=true)

def Good (o : Slot) (x : Config 17) (n : ℕ) : Prop :=
  ∃ y, run (board o) x n = some y ∧ Clean y

structure Path (o : Slot) (n : ℕ) (x y : Config 17) : Prop where
  dest : run (board o) x n = some y
  pass : ∀ t < n, Good o x t

def Result (o : Slot) (x : Config 17) : Option ℕ → Prop
  | none => ∀ t, Good o x t
  | some n => ∃ y, Path o n x y ∧ Clean y ∧ step (board o) y = none



variable {o : Slot} {x y z : Config 17} {a b c : Tape 17} {n m : ℕ}

theorem Path.empty (o : Slot) (x : Config 17) : Path o 0 x x :=
  ⟨rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩

theorem Path.passAfter (p : Path o n x y) (g : Good o y m) : Good o x (n+m) := by
  unfold Good
  rw [run_add,p.dest]
  exact g

theorem Path.join (p : Path o n x y) (q : Path o m y z) : Path o (n+m) x z := by
  refine ⟨by rw [run_add,p.dest];exact q.dest,?_⟩
  intro t h
  by_cases early : t<n
  · exact p.pass t early
  rw [show t=n+(t-n) by omega]
  exact p.passAfter (q.pass _ (by omega))

theorem Path.lift (p : Path o n x y) (f : Result o y none) : Result o x none := by
  intro t
  by_cases early : t<n
  · exact p.pass t early
  rw [show t=n+(t-n) by omega]
  exact p.passAfter (f (t-n))

theorem Path.stop (p : Path o n x y) (e : clear y = true) (h : step (board o) y = none) :
    Result o x (some n) := ⟨y,p,.inl e,h⟩

theorem forever {P : Config 17 → Prop}
    (f : ∀ c, P c → ∃ d t, 0<t ∧ Path o t c d ∧ P d) (start : P x) :
    Result o x none := by
  intro i
  induction i using Nat.strong_induction_on generalizing x with
  | ind i ih =>
    obtain ⟨d,t,l,p,h⟩ := f x start
    by_cases early : i<t
    · exact p.pass _ early
    rw [show i=t+(i-t) by omega]
    exact p.passAfter (ih (i-t) (by omega) h)

theorem quiet (o : Slot) (g : Go (board none) n a b) : Path o n (view a) (view b) := by
  have h := iterate_sound g
  refine ⟨(independence o h le_rfl).trans h,?_⟩
  intro t lt
  have p := (independence o h le_rfl).trans h
  rw [←Nat.add_sub_of_le lt.le,run_add] at p
  obtain ⟨z,e,_⟩ := Option.bind_eq_some_iff.mp p
  refine ⟨z,e,?_⟩
  left
  have alive : step (board none) z ≠ none := by
    rw [←Nat.add_sub_of_le lt.le,run_add,←independence o (iterate_sound g) lt.le,e] at h
    rw [show n-t=1+(n-t-1) by omega] at h
    change run (board none) z (1+(n-t-1))=some _ at h
    rw [run_add] at h
    change (step (board none) z).bind _=some _ at h
    intro dead
    rw [dead] at h
    contradiction
  by_cases k : z.1 = 9
  · have bit : z.2 0=true := by
      cases h0 : z.2 0
      · apply False.elim
        apply alive
        unfold step
        rw [k,h0]
        rfl
      · rfl
    simp [clear,k,bit]
  by_cases e4 : z.1 = 4
  · have bit : z.2 0=false := by
      cases h0 : z.2 0
      · rfl
      · apply False.elim
        apply alive
        unfold step
        rw [e4,h0]
        rfl
    simp [clear,e4,bit]
  simp [clear,k,e4]

def tick (o : Slot) (a : Tape 17) : Option (Tape 17) :=
  if clear (view a) then finiteStep (board o) a else none

def check (o : Slot) (n : ℕ) (a : Tape 17) : Option (Tape 17) :=
  Nat.rec (motive := fun _ => Option (Tape 17)) (some a)
    (fun _ prev => prev.bind (tick o)) n

theorem cert (o : Slot) (n : ℕ) (a b : Tape 17) (h : check o n a=some b) :
    Path o n (view a) (view b) := by
  induction n generalizing b with
  | zero =>
    change some a=some b at h
    cases h
    exact Path.empty o _
  | succ n ih =>
    change (check o n a).bind (tick o)=some b at h
    obtain ⟨w,g,k⟩ := Option.bind_eq_some_iff.mp h
    unfold tick at k
    split at k
    · next e =>
        apply (ih _ g).join
        refine ⟨iterate_sound (M := board o) (n := 1) (x := w) (y := b) k,?_⟩
        intro t l
        rw [show t=0 by omega]
        exact ⟨_,rfl,.inl e⟩
    · contradiction

theorem Result.clearAll {v : Option ℕ} (h : Result o x v)
    (e : run (board o) x n = some z) : Clean z := by
  have use : Good o x n → Clean z := by
    rintro ⟨w,a,c⟩
    cases Option.some.inj (a.symm.trans e)
    exact c
  cases v with
  | none => exact use (h n)
  | some m =>
    obtain ⟨y,p,c,k⟩ := h
    rcases lt_trichotomy n m with lt|eq|gt
    · exact use (p.pass n lt)
    · rw [eq,p.dest] at e
      cases e
      exact c
    rw [show n=m+(1+(n-m-1)) by omega,run_add,p.dest] at e
    change run (board o) y (1+(n-m-1))=some z at e
    rw [run_add] at e
    change (step (board o) y).bind _=some z at e
    rw [k] at e
    contradiction

def window (s : Fin 17) (w : Bits) (flag : Bool) (m : ℕ) : Tape 17 :=
  ⟨s,w,false,if flag then true :: zero m [] else zero m []⟩

theorem trim (s : Fin 17) (w : Bits) (flag : Bool) (m : ℕ) :
    view (window s w flag m) = view (window s w flag 0) := by
  refine Prod.ext rfl ?_
  funext i
  cases i with
  | negSucc => rfl
  | ofNat j =>
    cases j with
    | zero => rfl
    | succ j =>
      cases flag with
      | false => exact (allZero_zero m allZero_nil j).trans (allZero_nil j).symm
      | true =>
        cases j with
        | zero => rfl
        | succ j => exact (allZero_zero m allZero_nil j).trans (allZero_nil j).symm

theorem pump {o : Slot} {x : Config 17} {n : ℕ}
    (s : Fin 17) (flag : Bool) (p : Bits → Bits) (l : Bits) (m : ℕ)
    (k r : ℕ) (advance : Bits → Bits)
    (pre : Path o n x (view (window s (p l) flag m)))
    (positive : 0<k)
    (h : ∀ w, check o k (window s (p w) flag 0) =
      some (window s (p (advance w)) flag r)) : Result o x none := by
  rw [trim] at pre
  apply pre.lift
  apply forever (P := fun c => ∃ v, c = view (window s (p v) flag 0)) _ ⟨l,rfl⟩
  rintro _ ⟨w,rfl⟩
  exact ⟨_,k,positive,cert o k _ _ (h w),_,trim _ _ _ _⟩

end TM17.Stride.Birth
#print axioms TM17.Stride.Birth.pump
