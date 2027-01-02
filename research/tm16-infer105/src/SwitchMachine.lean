import SwitchCore
/-! Five machines on a two-way tape. A mode specifies which of the
two outcomes halt. The smaller machine has no halting instruction. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace TM104.Switch
open ZeroStart S

inductive Mode where
  | small | control (success failure : Bool)
  deriving DecidableEq

def Mode.size : Mode → ℕ
  | .small => 15
  | .control _ _ => 16

instance (m : Mode) : NeZero m.size := ⟨by cases m <;> simp [Mode.size]⟩

def Mode.halt (m : Mode) (ok : Bool) : Bool :=
  match m with
  | .small => false
  | .control a b => if ok then a else b

def idCode (m : Mode) : S → ℕ
  | N => 0 | A => 1 | B => 2 | D => 3 | E => 4 | F => 5 | G => 6 | H => 7
  | I => 8 | J => 9 | K => 10 | L => 11 | M => 12 | P => 13 | Q => 14
  | X => if m.halt true then 15 else 2
  | O => if m.halt false then 15 else 2

def number (m : Mode) (s : S) : Fin m.size :=
  ⟨idCode m s, by
    cases s <;> cases m <;> simp only [idCode,Mode.halt,Mode.size] <;>
      first | decide | split_ifs <;> decide⟩

def name {m : Mode} (q : Fin m.size) : S :=
  match q.val with
  | 0 => N | 1 => A | 2 => B | 3 => D | 4 => E | 5 => F | 6 => G | 7 => H
  | 8 => I | 9 => J | 10 => K | 11 => L | 12 => M | 13 => P | 14 => Q | _ => O

def encoded (m : Mode) (i : Instr S) : Instr (Fin m.size) :=
  (i.1,i.2.1,number m i.2.2)
def rule (m : Mode) : Rules (Fin m.size) :=
  fun q b => (prog (name (m:=m) q) b).map (encoded m)
def machine (m : Mode) (q : Fin m.size) := (rule m q false,rule m q true)

abbrev Frame (m : Mode) := Fin m.size × (ℤ → Bool)
def view (m : Mode) (x : Zipper S) : Frame m :=
  (number m x.state,cells x.back x.fore)
def step (m : Mode) (x : Frame m) : Option (Frame m) :=
  let r := machine m x.1
  (if x.2 0 then r.2 else r.1).map fun (w,d,q) =>
    let shift : Int := if d then 1 else -1
    (q, fun i => let j := i + shift; if j=0 then w else x.2 j)

theorem law (m : Mode) (s : S) (b : Bool) (a : Instr S) (h : prog s b=some a) :
    rule m (number m s) b=some (encoded m a) := by
  cases s <;> cases b <;> simp only [prog,Option.some.injEq,reduceCtorEq] at h
  all_goals subst a
  all_goals try rfl
  all_goals
    cases m with
    | small => rfl
    | control a b => cases a <;> cases b <;> rfl

theorem stepView (m : Mode) (x y : Zipper S) (h : tick prog x=some y) :
    step m (view m x) = some (view m y) := by
  rcases x with ⟨s,l,r⟩
  have center : cells l r 0 = front r := List.headD_eq_getD.symm
  have c : (if front r then (machine m (number m s)).2 else
      (machine m (number m s)).1) = rule m (number m s) (front r) := by
    cases front r <;> rfl
  simp only [tick] at h
  simp only [view,step,center,c]
  cases e : prog s (front r) with
  | none => simp [e] at h
  | some a =>
    rw [e,Option.map_some,Option.some.injEq] at h
    subst y
    rw [law _ _ _ _ e]
    rcases a with ⟨w,d,q⟩
    cases d
    · exact congrArg some (Prod.ext rfl (funext (fun i => (move_l l r w i).symm)))
    · exact congrArg some (Prod.ext rfl (funext (fun i => (move_r l r w i).symm)))

theorem project (m : Mode) {x y : Zipper S} {t : ℕ} (h : iter (tick prog) x t=some y) :
    iter (step m) (view m x) t = some (view m y) := by
  induction t generalizing y with
  | zero =>
    have e : x=y := Option.some.inj h
    rw [e];rfl
  | succ t ih =>
    change (iter _ _ t).bind _ = _ at h ⊢
    cases e : iter (tick prog) x t with
    | none => simp [e] at h
    | some z =>
      rw [e] at h
      rw [ih e]
      exact stepView _ _ _ h
end TM104.Switch
#print axioms TM104.Switch.project
