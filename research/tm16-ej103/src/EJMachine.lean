import EJRows
/-! Interpret the explicit 16-state binary machine on the two-sided tape.
The distinguished halt event is the first undefined transition. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace TM102.EJ
open ZeroStart S

def number : S → Fin 16
  | C => 0 | A => 1 | B => 2 | D => 3 | E => 4 | F => 5 | G => 6 | H => 7
  | I => 8 | K => 9 | L => 10 | M => 11 | N => 12 | O => 13 | P => 14 | Q => 15
def name : Fin 16 → S
  | 0 => C | 1 => A | 2 => B | 3 => D | 4 => E | 5 => F | 6 => G | 7 => H
  | 8 => I | 9 => K | 10 => L | 11 => M | 12 => N | 13 => O | 14 => P | _ => Q
theorem named (s : S) : name (number s)=s := by cases s <;> rfl
theorem numbered : ∀ j, number (name j)=j := by decide +kernel

abbrev Frame := Fin 16 × (ℤ → Bool)
def view (x : Zipper S) : Frame := (number x.state,cells x.back x.fore)
def encoded (i : Instr S) : Instr (Fin 16) := (i.1,i.2.1,number i.2.2)
def machine (q : Fin 16) :=
  ((prog (name q) false).map encoded,(prog (name q) true).map encoded)
def step (x : Frame) : Option Frame :=
  let r := machine x.1
  (if x.2 0 then r.2 else r.1).map fun (w,d,q) =>
    let shift : Int := if d then 1 else -1
    (q, fun i =>
      let j := i + shift
      if j=0 then w else x.2 j)

theorem stepView (x : Zipper S) :
    step (view x) = (tick prog x).map view := by
  rcases x with ⟨s,l,r⟩
  have center : cells l r 0 = front r := List.headD_eq_getD.symm
  simp only [view, step, center, tick, machine, named]
  cases front r
  · cases prog s false <;> try rfl
    rename_i a
    rcases a with ⟨w,d,q⟩
    cases d
    · exact congrArg some (Prod.ext rfl (funext (fun i => (move_l l r w i).symm)))
    · exact congrArg some (Prod.ext rfl (funext (fun i => (move_r l r w i).symm)))
  · cases prog s true <;> try rfl
    rename_i a
    rcases a with ⟨w,d,q⟩
    cases d
    · exact congrArg some (Prod.ext rfl (funext (fun i => (move_l l r w i).symm)))
    · exact congrArg some (Prod.ext rfl (funext (fun i => (move_r l r w i).symm)))

abbrev go := tick prog
theorem iterObserve (x : Zipper S) (t : ℕ) :
    iter step (view x) t = (iter go x t).map view := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (iter step _ t).bind step=((iter go _ t).bind go).map view
    rw [ih]
    cases iter go x t with
    | none => rfl
    | some y => exact stepView y

theorem liftPath {x y : Zipper S} (p : ZeroStart.Path go x y) :
    ZeroStart.Path step (view x) (view y) := by
  obtain ⟨t,e⟩ := p
  exact ⟨t,by rw [iterObserve,e];rfl⟩


def blank : Frame := (0,fun _ => false)
def row (n : ℕ) (l : Bits) := view (point (n-2) 2 l [])

theorem blankView : blank = view (seed C) := by
  refine Prod.ext rfl (funext fun i => ?_)
  cases i <;> rfl

theorem extra (s : Zipper S) (k : ℕ) :
    view ⟨s.state,s.back,s.fore ++ List.replicate k false⟩ = view s := by
  refine Prod.ext rfl (funext fun i => ?_)
  cases i with
  | ofNat i => exact SameBits.extend _ k i
  | negSucc i => rfl

theorem blankStart : iter step blank 173 = some (row 8 []) := by
  rw [blankView,iterObserve]
  change (iter (tick prog) (seed C) 173).map view = _
  rw [boot]
  exact congrArg some (extra started 1).symm

theorem travel (n : ℕ) (l : Bits) (h : 5 ≤ n) :
    ZeroStart.Path step (row n l) (row (rowNext n) (history n l)) := by
  have a := liftPath (scan n (n-2) 2 l [] h (capChoice n h).2.2 (by omega) (by omega))
  have e : view (point (n-2) 2 l (pad false 2 [])) = row n l :=
    extra (point (n-2) 2 l []) 2
  rw [e] at a
  unfold spare at a
  split at a
  · exact a
  · have f : view (point (rowNext n-2) 2 (history n l) [false]) = row (rowNext n) (history n l) :=
      extra (point (rowNext n-2) 2 (history n l) []) 1
    rw [f] at a
    exact a

def stream (n : ℕ) (l : Bits) : ℕ → Bits
  | 0 => l
  | i+1 => history (rowNext^[i] n) (stream n l i)

theorem track {n : ℕ} (h : Valid n) (l : Bits) (i : ℕ) :
    ZeroStart.Path step (row n l) (row (rowNext^[i] n) (stream n l i)) := by
  induction i with
  | zero => exact ZeroStart.Path.refl _ _
  | succ i ih =>
    rw [Function.iterate_succ_apply',stream]
    exact ih.trans (travel _ _ (by have := (iterValid h i).1;omega))

theorem absorbed {n : ℕ} (h : Valid n) (l : Bits) :
    ∃ a, ZeroStart.Path step (row n l) (row 10 a) := by
  obtain ⟨i,_,e⟩ := attract h
  have p := track h l i
  rw [e] at p
  exact ⟨_,p⟩

theorem to98 (l : Bits) (i : ℕ) (u : i ≤ 44) :
    ZeroStart.Path step (row 10 l) (row (10+2*i) l) := by
  induction i with
  | zero => exact ZeroStart.Path.refl _ _
  | succ i ih =>
    have hv : Valid (10+2*i) := ⟨by omega,by omega⟩
    have s := smallStep hv (by omega)
    have a := travel (10+2*i) l (by omega)
    rw [rowNext,history,ite_eq_left s,ite_eq_left s,
      show 10+2*i+2=10+2*(i+1) by omega] at a
    exact (ih (by omega)).trans a

theorem oneLap (l : Bits) : ZeroStart.Path step (row 10 l) (row 10 (block 88 l)) := by
  apply (to98 l 44 (by omega)).trans
  have a := travel 98 l (by omega)
  have b := special
  rw [b.2.2.2,history,ite_eq_right b.2.2.1,b.1] at a
  exact a

theorem blankTen : ZeroStart.Path step blank (row 10 []) := by
  have h : Valid 8 := ⟨by omega,by omega⟩
  have a := travel 8 [] (by omega)
  have b := smallStep h (by omega)
  rw [rowNext,history,ite_eq_left b,ite_eq_left b] at a
  exact (show ZeroStart.Path step blank (row 8 []) from ⟨173,blankStart⟩).trans a

end TM102.EJ
#print axioms TM102.EJ.absorbed
#print axioms TM102.EJ.oneLap
#print axioms TM102.EJ.blankTen
