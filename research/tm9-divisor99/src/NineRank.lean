import NineSpec
/-! Adapted from the R97 CoreSize16 classification.
Nineteen equations remain. Both the wrap and final output cells are free. -/
set_option autoImplicit false
namespace TM16.Nine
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
  | .m, t => if t == c.w then none else some (!c.v,false,.g)
  | .n, t => if t == c.v then some (!c.w,true,.n) else some (!c.w,true,.b)
  | .entry, t => if t == c.w then none else some (!c.v,false,.g)

def conforms (q : Labels σ) (z : Option (Instr Gate)) (a : Option (Instr σ)) : Prop :=
  match z with
  | none => True
  | some i => a = some (i.1,i.2.1,port q i.2.2)

variable {c : Code} {q : Labels σ} {P : Rules σ}

theorem forced (h : Bare P q c) (s : Gate) (t : Bool) :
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
      trivial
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

theorem consistent (h : Bare P q c) (n : Nat) (lhs rhs : Gate) (e : port q lhs = port q rhs) :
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


abbrev twin (c : Code) (i j : Fin 11) :=
  (i = 8 ∨ i = 10) ∧ (j = 8 ∨ j = 10 ∨ j = 6 ∧ c.w = c.v)
abbrev same (c : Code) (i j : Fin 11) := i = j ∨ twin c i j ∨ twin c j i
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 8192 in
theorem classify (c : Code) :
    ∀ i j : Fin 11, splitAt c 3 (ix i) (ix j) = false ↔
      same c i j := by
  rcases c with ⟨x,z,w,r,v,u⟩
  cases x <;> cases z <;> cases w <;> cases r <;> cases v <;> cases u <;>
    decide +kernel

theorem aliases (h : Bare P q c) (i j : Fin 11) (e : port q (ix i) = port q (ix j)) :
    same c i j :=
  (classify c i j).mp (consistent h 3 _ _ e)


def pick (i : Fin 9) : Fin 11 :=
  if i.val = 8 then 9 else ⟨i.val,by omega⟩

theorem rank (h : Bare P q c) :
    Function.Injective (fun i : Fin 9 => port q (ix (pick i))) := by
  intro i j eq
  have a := aliases h (pick i) (pick j) eq
  have avoid : ∀ z, pick z ≠ 8 ∧ pick z ≠ 10 := by decide +kernel
  rcases a with e | ⟨u,_⟩ | ⟨u,_⟩
  · have hp : ∀ i j, pick i = pick j → i = j := by decide +kernel
    exact hp _ _ e
  · exact False.elim (u.elim (avoid i).1 (avoid i).2)
  · exact False.elim (u.elim (avoid j).1 (avoid j).2)

theorem nine [Fintype σ] (h : Bare P q c) : 9 ≤ Fintype.card σ := by
  simpa using Fintype.card_le_of_injective _ (rank h)

/-- If only nine states are available all three ports are forced together. -/
theorem forcedTriple [Fintype σ] (h : Bare P q c) (sz : Fintype.card σ = 9) :
    q.entry = q.k ∧ q.m = q.k ∧ c.w = c.v := by
  have surj := ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨rank h,by simp [sz]⟩).2
  obtain ⟨i,hi⟩ := surj q.entry
  obtain ⟨j,hj⟩ := surj q.m
  have test : ∀ t, pick t ≠ 8 ∧ pick t ≠ 10 := by decide +kernel
  have e : pick i = 6 ∧ c.w = c.v := by
    have a := aliases h (pick i) 10 hi
    simpa [same,twin,(test i).1,(test i).2] using a
  have f : pick j = 6 ∧ c.w = c.v := by
    have a := aliases h (pick j) 8 hj
    simpa [same,twin,(test j).1,(test j).2] using a
  change port q (ix (pick i)) = q.entry at hi
  change port q (ix (pick j)) = q.m at hj
  rw [e.1] at hi
  rw [f.1] at hj
  exact ⟨hi.symm,hj.symm,e.2⟩

theorem colors (h : Counter P q c) (eq : q.m = q.k) (wv : c.w = c.v) :
    c.u = !c.v := by
  obtain ⟨z,hw,hz⟩ := h.wrap
  rw [eq,wv] at hw
  have hk := h.enterNext
  rw [wv] at hk
  have ez : z = q.n := congrArg (fun w => w.2.2) (Option.some.inj (hw.symm.trans hk))
  by_contra bad
  have uv : c.u = c.v := by cases hu : c.u <;> cases hv : c.v <;> simp_all
  rw [ez,uv,h.clear] at hz
  have nb : q.n = q.b := congrArg (fun w => w.2.2) (Option.some.inj hz)
  have hn := aliases h.toBare 9 1 nb
  simp [same,twin] at hn

theorem exactColors [Fintype σ] (h : Counter P q c) (sz : Fintype.card σ = 9) :
    q.entry = q.k ∧ q.m = q.k ∧ c.w = c.v ∧ c.u = !c.v := by
  obtain ⟨e,f,g⟩ := forcedTriple h.toBare sz
  exact ⟨e,f,g,colors h f g⟩

end TM16.Nine
#print axioms TM16.Nine.nine
#print axioms TM16.Nine.aliases
#print axioms TM16.Nine.exactColors
