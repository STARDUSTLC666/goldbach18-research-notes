import TmGoldbach17BlankSearch
/-!
# A sharp lower bound for the twenty equations of ZeroStart.Core

Only the equations in the official proof by dukedomlyx and OpenAI Codex
(commit 18907f35) are assumed. The two unspecified exits are left open.
The recursive comparison uses forced equalities of table entries. Its
input bits need not arise consecutively on a physical tape.
-/
set_option autoImplicit false

namespace TM16.CoreSize
open ZeroStart

inductive Gate where
  | a | b | f | g | h | i | k | l | m | n | entry
  deriving DecidableEq

variable {σ : Type}

def port (q : Labels σ) : Gate → σ
  | .a => q.a
  | .b => q.b
  | .f => q.f
  | .g => q.g
  | .h => q.h
  | .i => q.i
  | .k => q.k
  | .l => q.l
  | .m => q.m
  | .n => q.n
  | .entry => q.entry

/-- A missing value here denotes an unconstrained instruction. -/
def spec (c : Code) : Rules Gate
  | .a, t => if t == c.r then some (c.x,true,.a) else some (c.z,true,.k)
  | .b, t => if t == c.u then some (!c.w,true,.b) else some (!c.u,false,.entry)
  | .f, t => if t == c.v then some (!c.w,true,.f) else some (c.u,false,.m)
  | .g, t => if t == c.w then some (!c.r,false,.h) else some (c.v,false,.g)
  | .h, t => if t == c.z then some (c.r,false,.i) else some (c.r,false,.h)
  | .i, t => if t == c.x then some (c.z,true,.l) else some (!c.x,true,.a)
  | .k, t => if t == c.v then some (c.w,true,.n) else none
  | .l, t => if t == c.r then some (!c.z,true,.l) else some (c.w,true,.f)
  | .m, t => if t == c.w then some (c.w,true,.b) else some (!c.v,false,.g)
  | .n, t => if t == c.v then some (!c.w,true,.n) else some (!c.w,true,.b)
  | .entry, t => if t == c.w then none else some (!c.v,false,.g)

def conforms (q : Labels σ) (z : Option (Instr Gate)) (a : Option (Instr σ)) : Prop :=
  match z with
  | none => True
  | some i => a = some (i.1,i.2.1,port q i.2.2)

variable {c : Code} {q : Labels σ} {P : Rules σ}

theorem forced (h : Core P q c) (s : Gate) (t : Bool) :
    conforms q (spec c s t) (P (port q s) t) := by
  cases s with
  | a =>
    by_cases ht : t = c.r
    · simp only [ht, spec, beq_self_eq_true, ↓reduceIte]
      exact h.finishL
    · have eq : t = !c.r := by cases e : c.r <;> cases t <;> simp_all
      simp only [eq, spec, Bool.not_beq_self, Bool.false_eq_true, ↓reduceIte]
      exact h.see
  | b =>
    by_cases ht : t = c.u
    · simp only [ht, spec, beq_self_eq_true, ↓reduceIte]
      exact h.erase
    · have eq : t = !c.u := by cases e : c.u <;> cases t <;> simp_all
      simp only [eq, spec, Bool.not_beq_self, Bool.false_eq_true, ↓reduceIte]
      exact h.beginTrial
  | f =>
    by_cases ht : t = c.v
    · simp only [ht, spec, beq_self_eq_true, ↓reduceIte]
      exact h.advance
    · have eq : t = !c.v := by cases e : c.v <;> cases t <;> simp_all
      simp only [eq, spec, Bool.not_beq_self, Bool.false_eq_true, ↓reduceIte]
      exact h.turn
  | g =>
    by_cases ht : t = c.w
    · simp only [ht, spec, beq_self_eq_true, ↓reduceIte]
      exact h.divide
    · have eq : t = !c.w := by cases e : c.w <;> cases t <;> simp_all
      simp only [eq, spec, Bool.not_beq_self, Bool.false_eq_true, ↓reduceIte]
      exact h.restoreR
  | h =>
    by_cases ht : t = c.z
    · simp only [ht, spec, beq_self_eq_true, ↓reduceIte]
      exact h.again
    · have eq : t = !c.z := by cases e : c.z <;> cases t <;> simp_all
      simp only [eq, spec, Bool.not_beq_self, Bool.false_eq_true, ↓reduceIte]
      exact h.restoreL
  | i =>
    by_cases ht : t = c.x
    · simp only [ht, spec, beq_self_eq_true, ↓reduceIte]
      exact h.count
    · have eq : t = !c.x := by cases e : c.x <;> cases t <;> simp_all
      simp only [eq, spec, Bool.not_beq_self, Bool.false_eq_true, ↓reduceIte]
      exact h.leave
  | k =>
    by_cases ht : t = c.v
    · simp only [ht, spec, beq_self_eq_true, ↓reduceIte]
      exact h.enterNext
    · have eq : t = !c.v := by cases e : c.v <;> cases t <;> simp_all
      simp only [eq, spec, Bool.not_beq_self, Bool.false_eq_true, ↓reduceIte]
      trivial
  | l =>
    by_cases ht : t = c.r
    · simp only [ht, spec, beq_self_eq_true, ↓reduceIte]
      exact h.initialRun
    · have eq : t = !c.r := by cases e : c.r <;> cases t <;> simp_all
      simp only [eq, spec, Bool.not_beq_self, Bool.false_eq_true, ↓reduceIte]
      exact h.middle
  | m =>
    by_cases ht : t = c.w
    · simp only [ht, spec, beq_self_eq_true, ↓reduceIte]
      exact h.wrap
    · have eq : t = !c.w := by cases e : c.w <;> cases t <;> simp_all
      simp only [eq, spec, Bool.not_beq_self, Bool.false_eq_true, ↓reduceIte]
      exact h.reenter
  | n =>
    by_cases ht : t = c.v
    · simp only [ht, spec, beq_self_eq_true, ↓reduceIte]
      exact h.clear
    · have eq : t = !c.v := by cases e : c.v <;> cases t <;> simp_all
      simp only [eq, spec, Bool.not_beq_self, Bool.false_eq_true, ↓reduceIte]
      exact h.last
  | entry =>
    by_cases ht : t = c.w
    · simp only [ht, spec, beq_self_eq_true, ↓reduceIte]
      trivial
    · have eq : t = !c.w := by cases e : c.w <;> cases t <;> simp_all
      simp only [eq, spec, Bool.not_beq_self, Bool.false_eq_true, ↓reduceIte]
      exact h.first

def mismatch (rec : Gate → Gate → Bool) : Option (Instr Gate) → Option (Instr Gate) → Bool
  | some (u,d,lhs), some (v,e,rhs) => if u == v && d == e then rec lhs rhs else true
  | _, _ => false

def splitAt (c : Code) : Nat → Gate → Gate → Bool
  | 0, _, _ => false
  | k+1, lhs, rhs =>
    mismatch (splitAt c k) (spec c lhs false) (spec c rhs false) ||
    mismatch (splitAt c k) (spec c lhs true) (spec c rhs true)

theorem consistent (h : Core P q c) (n : Nat) (lhs rhs : Gate) (e : port q lhs = port q rhs) :
    splitAt c n lhs rhs = false := by
  induction n generalizing lhs rhs with
  | zero => rfl
  | succ n ih =>
    have same (t : Bool) :
        mismatch (splitAt c n) (spec c lhs t) (spec c rhs t) = false := by
      have ha := forced h lhs t
      have hb := forced h rhs t
      rw [e] at ha
      cases va : spec c lhs t with
      | none => rfl
      | some x =>
        cases vb : spec c rhs t with
        | none => cases x; rfl
        | some y =>
          obtain ⟨w,d,s⟩ := x
          obtain ⟨u,f,j⟩ := y
          simp only [va, conforms] at ha
          simp only [vb, conforms] at hb
          obtain ⟨rfl,rfl,eq⟩ : w = u ∧ d = f ∧ port q s = port q j := by
            simpa using ha.symm.trans hb
          simpa [mismatch] using ih s j eq
    simp [splitAt,same]

def ix (i : Fin 11) : Gate :=
  match i.val with
  | 0 => .a | 1 => .b | 2 => .f | 3 => .g | 4 => .h | 5 => .i
  | 6 => .k | 7 => .l | 8 => .m | 9 => .n | _ => .entry

abbrev partner (c : Code) (i : Fin 11) := i = 8 ∨ i = 6 ∧ c.w = c.v

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 8192 in
theorem classify (c : Code) :
    ∀ i j : Fin 11, splitAt c 3 (ix i) (ix j) = false ↔
      i = j ∨ (i = 10 ∧ partner c j) ∨ (j = 10 ∧ partner c i) := by
  rcases c with ⟨x,z,w,r,v,u⟩
  cases x <;> cases z <;> cases w <;> cases r <;> cases v <;> cases u <;>
    decide +kernel

theorem aliases (h : Core P q c) (i j : Fin 11) (e : port q (ix i) = port q (ix j)) :
    i = j ∨ (i = 10 ∧ partner c j) ∨ (j = 10 ∧ partner c i) :=
  (classify c i j).mp (consistent h 3 _ _ e)

theorem ten [Fintype σ] (h : Core P q c) : 10 ≤ Fintype.card σ := by
  let f := fun i : Fin 10 => port q (ix i.castSucc)
  have inj : Function.Injective f := by
    intro i j eq
    rcases aliases h i.castSucc j.castSucc eq with e | ⟨e,_⟩ | ⟨e,_⟩
    · exact Fin.ext (congrArg (@Fin.val 11) e)
    · have : i.val = 10 := congrArg (@Fin.val 11) e
      omega
    · have : j.val = 10 := congrArg (@Fin.val 11) e
      omega
  simpa using Fintype.card_le_of_injective f inj

theorem eleven [Fintype σ] (h : Core P q c)
    (left : ∀ v t, P q.entry c.w ≠ some (v,true,t)) : 11 ≤ Fintype.card σ := by
  have avoid (i : Fin 11) (p : partner c i) (eq : port q (ix 10) = port q (ix i)) : False := by
    rcases p with rfl | ⟨rfl,he⟩
    · change q.entry = q.m at eq
      apply left c.w q.b
      rw [eq,h.wrap]
    · change q.entry = q.k at eq
      apply left c.w q.n
      rw [eq]
      conv => lhs; arg 2; rw [he]
      exact h.enterNext
  have inj : Function.Injective (port q ∘ ix) := by
    intro i j eq
    change port q (ix i) = port q (ix j) at eq
    rcases aliases h i j eq with rfl | ⟨rfl,p⟩ | ⟨rfl,p⟩
    · rfl
    · exact False.elim (avoid j p eq)
    · exact False.elim (avoid i p eq.symm)
  simpa using Fintype.card_le_of_injective _ inj

def codeM : Gate → Fin 10
  | .a => 0
  | .b => 1
  | .f => 2
  | .g => 3
  | .h => 4
  | .i => 5
  | .k => 6
  | .l => 7
  | .m => 8
  | .n => 9
  | .entry => 8

def labelsM : Labels (Fin 10) := ⟨0,1,8,2,3,4,5,6,7,8,9⟩

def foldM (c : Code) : Rules (Fin 10) := fun i t =>
  (spec c (ix i.castSucc) t).map fun a => (a.1,a.2.1,codeM a.2.2)

theorem sharp (c : Code) : Core (foldM c) labelsM c := by
  constructor <;> simp [foldM,labelsM,ix,spec,codeM]


/-- The other possible identification shares the two complementary entries
of the partial specification. -/
def labelsK : Labels (Fin 10) := ⟨0,1,6,2,3,4,5,6,7,8,9⟩

def foldK (c : Code) : Rules (Fin 10) := fun i t =>
  if i == 6 && t == !c.w then some (!c.v,false,3) else
    (spec c (ix i.castSucc) t).map fun a => (a.1,a.2.1,port labelsK a.2.2)

theorem sharpK (c : Code) (eq : c.w = c.v) :
    Core (foldK c) labelsK c := by
  constructor <;> simp [foldK,labelsK,ix,spec,port,eq]

/-- With the entry port kept separate, both free cells may even be halting. -/
def labels11 : Labels (Fin 11) := ⟨0,1,10,2,3,4,5,6,7,8,9⟩

def free11 (c : Code) : Rules (Fin 11) := fun i t =>
  (spec c (ix i) t).map fun a => (a.1,a.2.1,port labels11 a.2.2)

theorem sharp11 (c : Code) :
    Core (free11 c) labels11 c ∧ free11 c labels11.entry c.w = none ∧
      free11 c labels11.k (!c.v) = none := by
  refine ⟨?_,?_,?_⟩
  · constructor <;> simp [free11,labels11,ix,spec,port]
  · simp [free11,labels11,ix,spec]
  · simp [free11,labels11,ix,spec]

end TM16.CoreSize
#print axioms TM16.CoreSize.classify
#print axioms TM16.CoreSize.ten
#print axioms TM16.CoreSize.eleven
#print axioms TM16.CoreSize.sharp
#print axioms TM16.CoreSize.sharpK
#print axioms TM16.CoreSize.sharp11
