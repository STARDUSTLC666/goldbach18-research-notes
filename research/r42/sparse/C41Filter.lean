import C41Gates
namespace Goldbach18F12.Clean34.Low41
open Ctrl38 Room39 Cell Blank40
variable {k : ℕ} {M : Machine k} {X Y z β : Fin k}
variable (c : Fresh12Clean M) (S : Setting c X Y z)

def pList : List Cell := commonP ++ moves .X ++
    [hit false false .Y,hit true false .Y,hit false false .Z,hit true false .Z]

def enters (t : Node) (p x u : Cell) : Bool := target t p || target t x || target t u

def vList (p x u : Cell) : List Cell :=
  if enters .Z p x u then cells else moves .Z

def resets : List Cell :=
  [hit false true .O,hit true false .O,hit false true .P,hit true false .P,hit false false .P]

def wList (p x u v : Cell) : List Cell :=
  if !enters .Y p x u then moves .Y
  else if reset p x || reset p u || reset p v then cells else resets

def admissible (g : Chart) : Bool :=
  links g.u g.v g.w && returns g.p g.x g.u g.v g.w && necessary g

def row (o x : Cell) (bad : Chart → Bool) (p u : Cell) : Bool :=
  (vList p x u).all fun v => (wList p x u v).all fun w =>
    let g : Chart := ⟨o,p,x,u,v,w⟩
    !admissible g || bad g

def block (o x : Cell) (bad : Chart → Bool) (ps : List Cell) : Bool :=
  ps.all fun p => cells.all fun u => row o x bad p u

theorem arrive {q : Node} {v : Cell} (h : target q v = true) : v ∈ moves q := by
  cases v with
  | skip | jam => contradiction
  | hit i j t =>
    have eq : q=t := eq_of_beq h
    subst t
    exact move_mem i j

theorem listed_v {p x u v : Cell} (a : v ∈ cells) (h : startsZ p x u v = true) :
    v ∈ vList p x u := by
  change (enters .Z p x u || target .Z v) = true at h
  unfold vList
  split
  · exact a
  · rename_i n
    exact arrive ((Bool.or_eq_true_iff.mp h).resolve_left n)

theorem listed_w {p x u v w : Cell} (a : w ∈ cells)
    (h : startsY p x u w = true) (r : returns p x u v w = true) :
    w ∈ wList p x u v := by
  change (enters .Y p x u || target .Y w) = true at h
  unfold wList
  split
  · rename_i n
    exact arrive ((Bool.or_eq_true_iff.mp h).resolve_left (by simpa using n))
  split
  · exact a
  · rename_i n
    have t := (Bool.or_eq_true_iff.mp r).resolve_left n
    simp [reset] at t
    simp [resets]
    grind

include S

theorem list_p : (chart c X Y z).p ∈ pList := by
  change encode c X Y z (act M c.qP true) ∈ _
  cases p : encode c X Y z (act M c.qP true) with
  | jam => exact False.elim (Room39.no_jam c _ p)
  | skip => decide
  | hit i j t =>
    have eq := (parsed c S).mp p
    cases t
    · exact False.elim (P_not_O c S.leg i j eq)
    · cases i <;> cases j <;> first | decide | exact False.elim (noP1LP c S.leg eq)
    · cases i <;> cases j <;> decide
    · have ny : ¬Active M c.qO z z Y false := by
        intro h
        obtain ⟨_,_,_,v⟩ := h.perform
        rw [S.dead] at v
        contradiction
      obtain rfl := p_left c S.leg ny eq (.inl rfl)
      cases i <;> decide
    · cases j
      · cases i <;> decide
      · exact False.elim (noP_stop c S.leg i eq)

theorem filter_ok (boot : reaches M (β,fun _ => false) (pair c.qO 2 2))
    {o x : Cell} {bad : Chart → Bool} (ok : block o x bad pList = true)
    (a : (chart c X Y z).o = o) (b : (chart c X Y z).x = x) :
    bad (chart c X Y z) = true := by
  let g := chart c X Y z
  have p : g.p ∈ pList := list_p c S
  have u : g.u ∈ cells := cell_mem (Room39.no_jam c _)
  have v : g.v ∈ vList g.p g.x g.u := listed_v (cell_mem (Room39.no_jam c _)) (entersZ c S)
  have ret := return_links c S
  have w : g.w ∈ wList g.p g.x g.u g.v :=
    listed_w (cell_mem (Room39.no_jam c _)) (entersY c S boot) ret.1
  have good : admissible g = true := by
    simp only [admissible,Bool.and_eq_true]
    exact ⟨⟨ret.2,ret.1⟩,necessary_sound c S⟩
  subst o x
  have t := List.all_eq_true.mp (List.all_eq_true.mp ok _ p) _ u
  have r := List.all_eq_true.mp (List.all_eq_true.mp t _ v) _ w
  change (!admissible g || bad g) = true at r
  simpa only [good,Bool.not_true,Bool.false_or] using r

end Goldbach18F12.Clean34.Low41
#print axioms Goldbach18F12.Clean34.Low41.filter_ok
