import ShuttleRow
/-! Minimality of two cells for a stateless first-output rule on
Shuttle. The one-cell rule can inspect the current state and scanned bit
and may wait any number of ordinary transitions before reporting. -/
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000
namespace TM17.Shuttle.One
abbrev Key := Fin 17 × Bool
abbrev Reader := Key → Option Bool

def first (f : Reader) (x : Config 17) (t : ℕ) (b : Bool) : Prop :=
  let atTime (i : ℕ) := (run table x i).bind fun y => f (y.1,y.2 0)
  atTime t=some b ∧ ∀ i, i<t → atTime i=none

def history : ℕ → Tape 17 → List Key
  | 0, _ => []
  | n+1, x => (x.s,x.here) :: match finiteStep table x with
    | none => []
    | some y => history n y

def trim (seen : List Key) : List Key → List Key
  | [] => []
  | a :: l => if a ∈ seen then trim seen l else a :: trim (a::seen) l

def keys (n fuel : ℕ) := trim [] (history fuel (pair (n-2) 2 [] []))

private def common : List Key :=
  [(1,true),(12,false),(6,false),(6,true),(7,false),(8,true),(0,false),
   (0,true),(10,false),(13,false),(13,true),(8,false),(11,false),(11,true),
   (5,false),(5,true),(7,true),(1,false)]

private def tailKeys : List Key :=
  [(10,true),(3,false),(4,false),(4,true),(3,true),(14,true),(16,true),
   (2,true),(15,false),(15,true),(2,false),(9,false),(9,true),(14,false),(16,false)]

private def bridge : Key := (12,true)

private theorem seven : keys 7 58 = common ++ [bridge] := by decide +kernel
private theorem eight : keys 8 103 = common ++ tailKeys := by decide +kernel
private theorem eleven : keys 11 378 = common ++ bridge :: tailKeys := by decide +kernel
private theorem covers : ∀ s : Fin 17, ∀ b : Bool, (s,b) ∈ common ++ bridge :: tailKeys := by decide +kernel

def pick (f : Reader) : List Key → Option Bool
  | [] => none
  | k :: ks => match f k with
    | none => pick f ks
    | some b => some b

variable {f : Reader} {t : ℕ} {b : Bool}

theorem pickTrim (l seen : List Key) (h : ∀ a ∈ seen, f a=none) :
    pick f (trim seen l)=pick f l := by
  induction l generalizing seen with
  | nil => rfl
  | cons a l ih =>
    rw [trim,pick]
    by_cases mem : a ∈ seen
    · rw [ite_eq_left mem,h a mem]
      exact ih seen h
    rw [ite_eq_right mem,pick]
    cases e : f a with
    | some => rfl
    | none =>
      apply ih
      intro k hk
      rcases List.mem_cons.mp hk with rfl|ht
      · exact e
      · exact h k ht

theorem pickAppend (a c : List Key) :
    pick f (a++c) = match pick f a with
    | none => pick f c
    | some b => some b := by
  induction a with
  | nil => rfl
  | cons k ks ih =>
    rw [List.cons_append,pick,pick]
    cases f k with
    | none => exact ih
    | some => rfl

theorem silent {l : List Key} (h : pick f l=none) : ∀ a ∈ l, f a=none := by
  induction l with
  | nil => simp
  | cons k ks ih =>
    rw [pick] at h
    cases hk : f k with
    | some =>
      rw [hk] at h
      contradiction
    | none =>
      rw [hk] at h
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ht
      · exact hk
      · exact ih h a ht

theorem first.tail {x y : Tape 17} (h : first f (view x) (t+1) b)
    (g : finiteStep table x=some y) : first f (view y) t b := by
  have eq (i : ℕ) : run table (view x) (i+1)=run table (view y) i := by
    rw [Nat.add_comm,run_add,iterate_sound (show iterate table x 1=some y from g)]
    rfl
  constructor
  · dsimp only
    rw [←eq]
    exact h.1
  · intro i hi
    dsimp only
    rw [←eq]
    exact h.2 (i+1) (by omega)

theorem correctHistory (m : ℕ) {x : Tape 17} (h : first f (view x) t b) :
    pick f (history m x)=none ∨ pick f (history m x)=some b := by
  induction m generalizing t x with
  | zero => exact Or.inl rfl
  | succ m ih =>
    rw [history,pick]
    cases t with
    | zero =>
      have out : f (x.s,x.here)=some b := h.1
      rw [out]
      exact Or.inr rfl
    | succ t =>
      have off : f (x.s,x.here)=none := h.2 0 (by omega)
      rw [off]
      cases g : finiteStep table x with
      | none => exact Or.inl rfl
      | some y => exact ih (h.tail g)

theorem correctKeys (m : ℕ) {n : ℕ} (h : first f (row n [] []) t b) :
    pick f (keys n m)=none ∨ pick f (keys n m)=some b := by
  unfold keys
  rw [pickTrim _ _ (by simp)]
  exact correctHistory m h

theorem incompatible {u v w : ℕ}
    (a : first f (row 7 [] []) u true) (c : first f (row 8 [] []) v true)
    (d : first f (row 11 [] []) w false) : False := by
  have ha := correctKeys 58 a
  have hc := correctKeys 103 c
  have hd := correctKeys 378 d
  rw [seven,pickAppend] at ha
  rw [eight,pickAppend] at hc
  rw [eleven] at hd
  rcases hd with never|hit
  · have off (k : Key) : f k=none := silent never _ (covers k.1 k.2)
    have hv := d.1
    dsimp only at hv
    cases hh : run table (row 11 [] []) w with
    | none => rw [hh] at hv;contradiction
    | some y =>
      rw [hh,Option.bind_some] at hv
      change f _=some false at hv
      rw [off] at hv
      contradiction
  · rw [pickAppend,pick] at hit
    rw [pick] at ha
    cases hh : pick f common <;> cases hb : f bridge <;>
      simp [hh,hb] at ha hc hit <;> grind

/-- Correctness even on standard rows with zero exterior. The reader
is fixed and has no extra memory, external clock, or access to n. -/
def solves (f : Reader) := ∀ n : ℕ, 4≤n →
  ∃ t b, first f (row n [] []) t b ∧ (b=true ↔ Has n)

theorem cannot (f : Reader) : ¬solves f := by
  intro good
  obtain ⟨u,a,ha,sa⟩ := good 7 (by decide)
  obtain ⟨v,c,hc,sc⟩ := good 8 (by decide)
  obtain ⟨w,d,hd,sd⟩ := good 11 (by decide)
  have ea : a=true := sa.mpr ⟨2,5,by decide,by decide,rfl⟩
  have ec : c=true := sc.mpr ⟨3,5,by decide,by decide,rfl⟩
  have ed : d=false := by
    apply Bool.eq_false_iff.mpr
    intro e
    obtain ⟨x,y,hx,hy,sum⟩ := sd.mp e
    have reject11 : ∀ i j : Fin 12,
        i.val.Prime → j.val.Prime → i.val+j.val≠11 := by decide +kernel
    exact reject11 ⟨x,by omega⟩ ⟨y,by omega⟩ hx hy sum
  subst a c d
  exact incompatible ha hc hd

end TM17.Shuttle.One
#print axioms TM17.Shuttle.One.incompatible
#print axioms TM17.Shuttle.One.cannot
