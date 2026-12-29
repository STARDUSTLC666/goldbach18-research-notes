import Divide6
/-! Adding two states turns divisibility into a genuine halting test.
The truth value selects the accepting branch. -/
set_option autoImplicit false
set_option maxHeartbeats 7000000
namespace Slide6.Sense
open SixTape

abbrev T := Fin 8
abbrev Z8 := Zipper T
abbrev X : T := 6
abbrev Y : T := 7

def inject (i : S) : T := ⟨i.val,by omega⟩
def expand (x : Z) : Z8 := ⟨inject x.state,x.back,x.fore⟩
def liftMove (v : Instr S) : Instr T := (v.1,v.2.1,inject v.2.2)

/-- At Y a zero is equivalent to divisibility. With accept=true, halt
in that case. The other branch turns left and escapes along zeros. -/
def table (accept : Bool) (u : T) (b : Bool) : Option (Instr T) :=
  if a : u.val<6 then
    if u=0 ∧ b=false then some (false,true,X)
    else (prog ⟨u.val,a⟩ b).map liftMove
  else if u=X then some (false,true,if b then Y else X)
  else if b=accept then some (b,false,inject H) else none

abbrev go8 (c : Bool) := tick (table c)
def start (d t : ℕ) := expand (before 0 d t [false] [])
def sense (d t : ℕ) : Z8 :=
  ⟨Y,pad false (t+t/d+2) [],pad true (d-1-t%d) (false::pad true (t%d+1) [])⟩
def clock (d t : ℕ) := time 0 d t + (t+t/d+2)

theorem compatible (c : Bool) (q : S) (b : Bool) :
    ∀ m, prog q b=some m → table c (inject q) b=some (liftMove m) := by
  intro m h
  have e : ¬ (inject q=0 ∧ b=false) := by
    rintro ⟨a,rfl⟩
    have w : q=0 := Fin.ext (show q.val=0 from congrArg (fun y : T => y.val) a)
    subst q
    contradiction
  rw [table,dite_eq_left (show (inject q).val<6 from q.isLt),ite_eq_right e]
  change (prog q b).map liftMove=_
  rw [h]; rfl

theorem raised (c : Bool) {x y : Z} (ok : go x=some y) :
    go8 c (expand x)=some (expand y) := by
  obtain ⟨s,l,r⟩ := x
  change (prog s (front r)).map _ = _ at ok
  cases e : prog s (front r) with
  | none => simp [e] at ok
  | some v =>
    obtain ⟨w,d,q⟩ := v
    rw [e,Option.map_some] at ok
    have eq := Option.some.inj ok
    subst y
    change (table c (inject s) (front r)).map _=_
    rw [compatible c _ _ _ e];cases d <;> rfl

theorem simulation (c : Bool) {x y : Z} {n : ℕ} (ok : Run n x y) :
    iter (go8 c) (expand x) n=some (expand y) := by
  induction n generalizing y with
  | zero => exact congrArg some (congrArg expand (Option.some.inj ok))
  | succ n ih =>
    change (iter go x n).bind go=some y at ok
    obtain ⟨z,a,b⟩ := Option.bind_eq_some_iff.mp ok
    exact Option.bind_eq_some_iff.mpr ⟨_,ih a,raised c b⟩

theorem scan (c : Bool) (n : ℕ) (l r : Bits) :
    iter (go8 c) ⟨X,l,pad false n (true::r)⟩ (n+1)=
      some ⟨Y,pad false (n+1) l,r⟩ := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    have first : iter (go8 c) ⟨X,l,false::pad false n (true::r)⟩ 1=
        some ⟨X,false::l,pad false n (true::r)⟩ := rfl
    have tail := ih (false::l)
    rw [pad_append] at tail
    rw [pad_s false n,Nat.add_comm (n+1) 1]
    have path := followed first tail
    rw [Nat.add_comm 1 (n+1)] at path
    simpa only [Nat.add_comm 1 (n+1)] using path

theorem ready (c : Bool) (d t : ℕ) (h : 0<d) :
    iter (go8 c) (start d t) (clock d t)=some (sense d t) := by
  have a := simulation c (divide 0 d t h [false] [])
  let r := pad true (d-1-t%d) (false::pad true (t%d+1) [])
  have turn : iter (go8 c) (expand (after 0 d t [false] [])) 1 =
    some ⟨X,[false],pad false (t+t/d) (true::r)⟩ := by
    unfold after ring
    rw [Nat.zero_add]
    rfl
  have path := followed (followed a turn) (scan c (t+t/d) [false] r)
  rw [show time 0 d t + 1 + (t+t/d+1)=clock d t by unfold clock;omega] at path
  rw [show pad false (t+t/d+1) [false]=pad false (t+t/d+2) []
    from pad_append _ _ _] at path
  exact path

theorem result (d t : ℕ) (h : 0<d) :
    front (sense d t).fore=false ↔ d ∣ t+1 := by
  change front (pad true (d-1-t%d) (false::_))=false ↔ _
  rw [Nat.dvd_iff_mod_eq_zero,gap]
  have lt := Nat.mod_lt t h
  by_cases eq : t%d+1=d
  · rw [eq,Nat.mod_self,show d-1-t%d=0 by omega]
    exact iff_of_true rfl rfl
  · rw [Nat.mod_eq_of_lt (show t%d+1<d by omega)]
    obtain ⟨i,p⟩ : ∃ i,d-1-t%d=i+1 := ⟨d-1-t%d-1,by omega⟩
    rw [p,pad_s]
    exact iff_of_false (by change ¬ (true=false);decide) (by omega)

end Slide6.Sense
#print axioms Slide6.Sense.ready
#print axioms Slide6.Sense.result
