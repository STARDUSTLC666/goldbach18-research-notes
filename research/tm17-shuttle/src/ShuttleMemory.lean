import ShuttleRow
/-! A one-bit observer. At each time it reads the state and the scanned
symbol, then updates its single bit. The bit is external to the machine.
The proof covers all times on any initial configuration in state B. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace TM17.Shuttle.Memory

def update (s : Fin 17) (x m : Bool) : Bool :=
  x && (s==1 || s==10 || (s==3 && m))

def emit (s : Fin 17) (x m : Bool) : Option Bool :=
  if m && x then
    if s=14 then some true else if s=12 then some false else none
  else none

def memory (c : Config 17) : ℕ → Bool
  | 0 => false
  | t+1 => match run table c t with
    | none => false
    | some y => update y.1 (y.2 0) (memory c t)

def seen (c : Config 17) (t : ℕ) : Option Bool :=
  (run table c t).bind fun y => emit y.1 (y.2 0) (memory c t)

def first (c : Config 17) (t : ℕ) (b : Bool) : Prop :=
  seen c t=some b ∧ ∀ i, i<t → seen c i=none

private def target (s : Fin 17) (l x r : Bool) : Option Bool :=
  if s=3 then
    if x && !l && r then some true else none
  else if s=1 then
    if x && l then some false else none
  else none

/-- On entering D, the bit encodes whether the symbol just written
to the immediate left was zero. No other state needs a prior constraint. -/
def Valid (c : Config 17) (m : Bool) := c.1=3 → m= !(c.2 (-1))

private def check (s : Fin 17) (l x r m : Bool) : Bool :=
  match act table s x with
  | none => false
  | some (w,d,z) =>
    let a := update s x m
    decide ((z=3 → d=true ∧ a= !w) ∧
      emit z (if d then r else l) a = target s l x r)

private theorem cases34 : ∀ s : Fin 17, ∀ l x r m : Bool,
    (s=3 → m= !l) → check s l x r m=true := by decide +kernel

theorem transfer {c : Config 17} {m : Bool} (h : Valid c m) :
    ∃ y, step table c=some y ∧ Valid y (update c.1 (c.2 0) m) ∧
      emit y.1 (y.2 0) (update c.1 (c.2 0) m)=readout c := by
  have good := cases34 c.1 (c.2 (-1)) (c.2 0) (c.2 1) m h
  unfold check at good
  cases eq : act table c.1 (c.2 0) with
  | none =>
    rw [eq] at good
    contradiction
  | some k =>
    obtain ⟨w,d,z⟩ := k
    rw [eq] at good
    have cond : (z=3 → d=true ∧ update c.1 (c.2 0) m= !w) ∧
        emit z (if d then c.2 1 else c.2 (-1)) (update c.1 (c.2 0) m) =
          target c.1 (c.2 (-1)) (c.2 0) (c.2 1) := of_decide_eq_true good
    let y : Config 17 := (z, fun i =>
      let j := i + (if d then (1 : ℤ) else -1)
      if j=0 then w else c.2 j)
    refine ⟨y,?_,?_,?_⟩
    · unfold step
      unfold act at eq
      dsimp only
      rw [eq]
      rfl
    · intro ez
      obtain ⟨rfl,bit⟩ := cond.1 ez
      exact bit
    · cases d <;> exact cond.2

theorem invariant {c : Config 17} (start : c.1=1) (t : ℕ) :
    ∃ y, run table c t=some y ∧ Valid y (memory c t) := by
  induction t with
  | zero =>
    refine ⟨c,rfl,?_⟩
    intro bad
    rw [start] at bad
    contradiction
  | succ t ih =>
    obtain ⟨x,atX,g⟩ := ih
    obtain ⟨y,next,good,_⟩ := transfer g
    refine ⟨y,?_,?_⟩
    · change (run table c t).bind (step table)=some y
      rw [atX,Option.bind_some]
      exact next
    · rw [memory,atX]
      exact good

theorem delay {c : Config 17} (start : c.1=1) (t : ℕ) :
    seen c (t+1) = observed c t := by
  obtain ⟨x,atX,g⟩ := invariant start t
  obtain ⟨y,next,_,same⟩ := transfer g
  have atY : run table c (t+1)=some y := by
    change (run table c t).bind (step table)=some y
    rw [atX,Option.bind_some]
    exact next
  unfold seen observed
  rw [memory,atY,atX,Option.bind_some,Option.bind_some]
  exact same

theorem firstIff {c : Config 17} (start : c.1=1) (t : ℕ) (b : Bool) :
    first c (t+1) b ↔ First c t b := by
  constructor
  · intro h
    refine ⟨(delay start t).symm.trans h.1,?_⟩
    intro i lt
    rw [←delay start]
    exact h.2 (i+1) (by omega)
  · intro h
    refine ⟨(delay start t).trans h.1,?_⟩
    rintro (_|i) lt
    · rfl
    · rw [delay start]
      exact h.2 i (by omega)

theorem joint {n : ℕ} (hn : 4≤n) (l r : Bits) :
    ∃ t b, First (row n l r) t b ∧ FirstTwo (row n l r) (t+1) b ∧
      first (row n l r) (t+1) b ∧ (b=true ↔ Has n) := by
  obtain ⟨t,b,g,g',spec⟩ := jointRow hn l r
  exact ⟨t,b,g,g',(firstIff rfl t b).mpr g,spec⟩

end TM17.Shuttle.Memory
#print axioms TM17.Shuttle.Memory.transfer
#print axioms TM17.Shuttle.Memory.delay
#print axioms TM17.Shuttle.Memory.firstIff
#print axioms TM17.Shuttle.Memory.joint
