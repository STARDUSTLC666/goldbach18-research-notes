import CascadeCore
/-! The two finite automata read each half of the tape from the outside in.
A mask records admissible pairs of automaton states for a machine state
and scanned symbol. Bit 9*l+r is the entry for states l and r.
The transition check quantifies over the symbol about to be read and the
remaining half of the tape. No bound is placed on either half or time. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
namespace TM17.Cascade.Sparse

abbrev West := Fin 4
abbrev East := Fin 9

def west (b : Bool) : West → West
  | 0 => if b then 1 else 0
  | 1 => if b then 2 else 1
  | 2 => if b then 3 else 1
  | _ => if b then 3 else 1

def east (b : Bool) : East → East
  | 0 => if b then 1 else 0
  | 1 => if b then 3 else 2
  | 2 => if b then 7 else 2
  | 3 => if b then 5 else 4
  | 4 => if b then 4 else 6
  | 5 => if b then 5 else 4
  | 6 => if b then 6 else 6
  | 7 => if b then 5 else 8
  | _ => if b then 5 else 8

def mask (b : Bool) : Fin 17 → ℕ
  | 0 => if b then 0xdfeff7e01 else 0x178bf5e07
  | 1 => if b then 0x028140a05 else 0xc3e1f0e07
  | 2 => if b then 0x000000005 else 0x028140b17
  | 3 => if b then 0x000000a01 else 0x000030e07
  | 4 => if b then 0x000000fab else 0x040231e2f
  | 5 => if b then 0xd7ebf5e01 else 0xc3e1f0e07
  | 6 => if b then 0xd7ebf5faf else 0xd7ebf5faf
  | 7 => if b then 0xdfeff7fbf else 0xdfeff7fbf
  | 8 => if b then 0x5fafd7ebb else 0xdfeff7ebf
  | 9 => if b then 0xc3e1f0f87 else 0xc3e1f0fff
  | 10 => if b then 0x000035e01 else 0x000030e07
  | 11 => if b then 0xdfeff7fbf else 0xd7ebf5e2f
  | 12 => if b then 0xc3e1f0f87 else 0xc3e1f0e87
  | 13 => if b then 0x006bf5e01 else 0x0061f0e07
  | 14 => if b then 0x00000048b else 0x45229168f
  | 15 => if b then 0x0381c0e01 else 0x000040e07
  | _ => if b then 0x000000001 else 0x0001c0207

def valid (s : Fin 17) (b : Bool) (l : West) (r : East) : Bool :=
  (mask b s).testBit (9*l.val+r.val)

def closed (s : Fin 17) (b : Bool) (a : Option (Move 17)) (d : Bool) (l : West) (r : East) : Bool :=
  match a with
  | none => true
  | some (w,true,t) => !valid s b l (east d r) || valid t d (west w l) r
  | some (w,false,t) => !valid s b (west d l) r || valid t d l (east w r)

def Fits (M : Machine 17) : Prop :=
  ∀ s b d l r, closed s b (act M s b) d l r=true

theorem table : Fits board := by unfold Fits; decide +kernel

/-- Q reading one may use any of the 68 instructions or stop. Any
subset of the other slots may simultaneously be replaced by stops. -/
theorem editQ {M : Machine 17}
    (h : ∀ s b, s≠16 ∨ b=false → act M s b=none ∨ act M s b=act board s b) : Fits M := by
  intro s b d l r
  by_cases e : s≠16 ∨ b=false
  · rcases h s b e with a|a
    · rw [a];rfl
    · rw [a];exact table _ _ _ _ _
  have es : s=16 := by by_contra k;exact e (Or.inl k)
  have eb : b=true := by cases b <;> simp_all
  subst s b
  cases act M 16 true with
  | none => rfl
  | some a =>
    have ok : ∀ w u t x y z, closed 16 true (some (w,u,t)) x y z=true := by decide +kernel
    exact ok a.1 a.2.1 a.2.2 d l r

theorem readB : ∀ l r, valid 1 true l r=true → r=0 ∨ r=2 := by decide +kernel

def leftClass : Bits → West := List.foldr west 0
def rightClass : Bits → East := List.foldr east 0

def Safe (x : Tape 17) : Prop :=
  valid x.s x.here (leftClass x.left) (rightClass x.right)=true

theorem tailLeft (l : Bits) : leftClass l=west (l[0]?.getD false) (leftClass l.tail) := by
  cases l <;> rfl

theorem tailRight (r : Bits) : rightClass r=east (r[0]?.getD false) (rightClass r.tail) := by
  cases r <;> rfl

theorem next {M : Machine 17} (fit : Fits M) {x : Tape 17} (h : Safe x)
    {a : Move 17} (e : act M x.s x.here=some a) : Safe (moveTape x a) := by
  obtain ⟨s,l,b,r⟩ := x
  change valid s b (leftClass l) (rightClass r)=true at h
  change act M s b=some a at e
  obtain ⟨w,d,t⟩ := a
  cases d with
  | false =>
    have g := fit s b (l[0]?.getD false) (leftClass l.tail) (rightClass r)
    rw [tailLeft] at h
    simp only [closed,e,h,Bool.not_true,Bool.false_or] at g
    exact g
  | true =>
    have g := fit s b (r[0]?.getD false) (leftClass l) (rightClass r.tail)
    rw [tailRight] at h
    simp only [closed,e,h,Bool.not_true,Bool.false_or] at g
    exact g

theorem forever {M : Machine 17} (fit : Fits M) {x : Tape 17} (h : Safe x)
    {t : ℕ} {c : Config 17} (g : run M (view x) t=some c) :
    ∃ y, view y=c ∧ Safe y := by
  induction t generalizing c with
  | zero => exact ⟨x,Option.some.inj g,h⟩
  | succ t ih =>
    rw [run_add] at g
    cases f : run M (view x) t with
    | none => rw [f] at g;contradiction
    | some z =>
      obtain ⟨y,rfl,a⟩ := ih f
      rw [f,Option.bind_some] at g
      cases e : act M y.s y.here with
      | none =>
        change step M (view y)=some c at g
        unfold step at g
        change (act M y.s y.here).map _=some c at g
        rw [e] at g;contradiction
      | some m =>
        have k : iterate M y 1=some (moveTape y m) := by
          change (act M y.s y.here).map (moveTape y)=_
          rw [e];rfl
        rw [iterate_sound k] at g
        exact ⟨_,Option.some.inj g,next fit a e⟩

end TM17.Cascade.Sparse
#print axioms TM17.Cascade.Sparse.table
#print axioms TM17.Cascade.Sparse.editQ
#print axioms TM17.Cascade.Sparse.forever
