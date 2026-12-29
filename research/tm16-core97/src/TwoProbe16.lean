import TmGoldbach17BlankSearch

/-!
# Two short experiments distinguish all 17 ports

We vary all six bits of the descending trial core of the accepted solution
by dukedomlyx and OpenAI Codex (upstream commit 18907f35).
The two non-core exits and six controller rows are fixed as below.
The 64 variants need not implement a correct search. This is an obstruction
to preserving their local behaviour, with no lower bound on blank search
in general. Both experiments below use deliberately supplied nonblank tapes.
-/
set_option autoImplicit false
namespace TM16.TwoProbe
open ZeroStart
open ZeroStart.Ascent (S)
open ZeroStart.Ascent.S

def colored (c : Code) : Rules S
  | A, b => if b == c.r then some (c.x,true,A) else some (c.z,true,K)
  | B, b => if b == c.u then some (!c.w,true,B) else some (!c.u,false,C)
  | C, b => if b == c.w then some (true,false,F) else some (!c.v,false,G)
  | F, b => if b == c.v then some (!c.w,true,F) else some (c.u,false,M)
  | G, b => if b == c.w then some (!c.r,false,H) else some (c.v,false,G)
  | H, b => if b == c.z then some (c.r,false,I) else some (c.r,false,H)
  | I, b => if b == c.x then some (c.z,true,L) else some (!c.x,true,A)
  | K, b => if b == c.v then some (c.w,true,N) else some (false,true,D)
  | L, b => if b == c.r then some (!c.z,true,L) else some (c.w,true,F)
  | M, b => if b == c.w then some (c.w,true,B) else some (!c.v,false,G)
  | N, b => if b == c.v then some (!c.w,true,N) else some (!c.w,true,B)
  | s, b => Glory.prog s b

theorem hasCore (c : Code) : Core (colored c) Glory.marks c := by
  constructor <;> simp [Glory.marks, colored]

theorem accepted : colored Glory.code = Glory.prog := by
  funext s b
  cases s <;> cases b <;> rfl

variable {σ : Type}

/-- Record just the writes and directions, truncating at a missing command. -/
def trace (m : Rules σ) : Nat → Zipper σ → List (Bool × Bool)
  | 0, _ => []
  | k+1, z =>
    match m z.state (front z.fore) with
    | none => []
    | some a => (a.1,a.2.1) :: trace m k (swing z.back z.fore a)

/-- First tape has ones at −1 and 0. Second tape has its only one at +1. -/
def probe (m : Rules σ) (s : σ) :=
  (trace m 3 ⟨s,[true],[true]⟩,trace m 3 ⟨s,[],[false,true]⟩)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem distinct (c : Code) :
    Function.Injective (probe (colored c) ∘ Glory.label) := by
  apply List.nodup_ofFn.mp
  rcases c with ⟨x,z,w,r,v,u⟩
  cases x <;> cases z <;> cases w <;> cases r <;> cases v <;> cases u <;>
    decide +kernel

theorem necessary [Fintype σ] (c : Code) (m : Rules σ)
    (assign : Fin 17 → σ)
    (h : ∀ i, probe m (assign i) = probe (colored c) (Glory.label i)) :
    17 ≤ Fintype.card σ := by
  have inj : Function.Injective assign := by
    intro i j e
    exact distinct c ((h i).symm.trans ((congrArg (probe m) e).trans (h j)))
  simpa using Fintype.card_le_of_injective assign inj

theorem noSixteen (c : Code) (m : Rules (Fin 16)) :
    ¬ ∃ assign : Fin 17 → Fin 16,
      ∀ i, probe m (assign i) = probe (colored c) (Glory.label i) := by
  rintro ⟨f,hf⟩
  have := necessary c m f hf
  simp at this

theorem official (m : Rules (Fin 16)) :
    ¬ ∃ assign : Fin 17 → Fin 16,
      ∀ i, probe m (assign i) = probe Glory.prog (Glory.label i) := by
  rw [← accepted]
  exact noSixteen Glory.code m

/-- On one fixed tape, two ports have the same first command, including the
successor. Consequently they cannot be told apart in any time budget. -/
theorem oneTape (c : Code) (l r : Bits) :
    ∃ i j : Fin 17, i ≠ j ∧ ∀ k, trace (colored c) k ⟨Glory.label i,l,r⟩ =
      trace (colored c) k ⟨Glory.label j,l,r⟩ := by
  have e : ∃ i j : Fin 17, i ≠ j ∧
      colored c (Glory.label i) (front r) = colored c (Glory.label j) (front r) := by
    cases h : front r <;> cases hw : c.w
    · exact ⟨12,3,by decide,by simp [Glory.label,colored,hw,Glory.prog]⟩
    · exact ⟨12,0,by decide,by simp [Glory.label,colored,hw]⟩
    · exact ⟨12,0,by decide,by simp [Glory.label,colored,hw]⟩
    · exact ⟨12,14,by decide,by simp [Glory.label,colored,hw,Glory.prog]⟩
  obtain ⟨i,j,d,eq⟩ := e
  refine ⟨i,j,d,?_⟩
  rintro (_|k)
  · rfl
  · simp only [trace,eq]

/-- One of the recolorings makes ports L and J agree for two steps,
regardless of what is put on the tape. -/
def hard : Code := ⟨false,true,false,false,true,true⟩

theorem twoSteps (l r : Bits) :
    trace (colored hard) 2 ⟨L,l,r⟩ = trace (colored hard) 2 ⟨J,l,r⟩ := by
  rcases r with _ | ⟨b, _ | ⟨b',t⟩⟩
  · rfl
  · cases b <;> rfl
  · cases b <;> cases b' <;> rfl


/-- Two steps depend only on three tape bits. -/
theorem localTwo (m : Rules σ) (s : σ) (l r : Bits) :
    trace m 2 ⟨s,l,r⟩ =
      trace m 2 ⟨s,[front l],[front r, front r.tail]⟩ := by
  cases h : m s (front r) with
  | none =>
    simp only [trace, show ∀ (x : Bool) (y : Bits), front (x::y) = x from fun _ _ => rfl, h]
  | some a =>
    obtain ⟨w,d,t⟩ := a
    cases d <;>
      simp only [trace, show ∀ (x : Bool) (y : Bits), front (x::y) = x from fun _ _ => rfl,
        h, swing, Bool.false_eq_true, ↓reduceIte, List.tail_cons]

def pairTwo (m : Rules σ) (l r l' r' : Bits) (s : σ) :=
  (trace m 2 ⟨s,l,r⟩, trace m 2 ⟨s,l',r'⟩)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem localCriterion (a b c d e f : Bool) :
    (List.ofFn (pairTwo Glory.prog [a] [b,c] [d] [e,f] ∘ Glory.label)).Nodup ↔
      b ≠ e ∧ c = f := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide +kernel

/-- For the accepted table, the exact two-tape two-step criterion:
opposite current bits and equal right neighbors. Left neighbors are free. -/
theorem criterion (l r l' r' : Bits) :
    Function.Injective (pairTwo Glory.prog l r l' r' ∘ Glory.label) ↔
      front r ≠ front r' ∧ front r.tail = front r'.tail := by
  have eq : pairTwo Glory.prog l r l' r' =
      pairTwo Glory.prog [front l] [front r,front r.tail] [front l'] [front r',front r'.tail] := by
    funext s
    exact Prod.ext (localTwo _ _ _ _) (localTwo _ _ _ _)
  rw [eq, ← List.nodup_ofFn]
  exact localCriterion _ _ _ _ _ _

theorem blankMarked (m : Rules (Fin 16)) :
    ¬ ∃ assign : Fin 17 → Fin 16, ∀ i,
      pairTwo m [] [] [] [true] (assign i) =
        pairTwo Glory.prog [] [] [] [true] (Glory.label i) := by
  rintro ⟨f,hf⟩
  have hi := (criterion [] [] [] [true]).mpr (by decide)
  have inj : Function.Injective f := by
    intro i j e
    exact hi ((hf i).symm.trans ((congrArg (pairTwo m [] [] [] [true]) e).trans (hf j)))
  have := Fintype.card_le_of_injective f inj
  simp at this

theorem oneStep (l r : Bits) :
    trace Glory.prog 1 ⟨I,l,r⟩ = trace Glory.prog 1 ⟨K,l,r⟩ := by
  rcases r with _ | ⟨b,t⟩
  · rfl
  · cases b <;> rfl

end TM16.TwoProbe
#print axioms TM16.TwoProbe.hasCore
#print axioms TM16.TwoProbe.distinct
#print axioms TM16.TwoProbe.noSixteen
#print axioms TM16.TwoProbe.official
#print axioms TM16.TwoProbe.oneTape
#print axioms TM16.TwoProbe.twoSteps
#print axioms TM16.TwoProbe.criterion
#print axioms TM16.TwoProbe.blankMarked
#print axioms TM16.TwoProbe.oneStep
