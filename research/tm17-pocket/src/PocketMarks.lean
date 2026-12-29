import PocketVerify
/-! Integer coordinates for the compact starts. The bit at -3
is the low bit. The number of marks is counted directly on tape. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace TM17.Next.Pocket
open Cross

def packed (a b c d e f g : Bool) : Fin 128 :=
  ⟨(a.toNat+2*b.toNat+4*c.toNat+8*d.toNat+16*e.toNat+32*f.toNat+64*g.toNat)%128,
    Nat.mod_lt _ (by decide)⟩

def mask (x : X) := packed (x.2 (-3)) (x.2 (-2)) (x.2 (-1)) (x.2 0)
  (x.2 1) (x.2 2) (x.2 3)

def weight (x : X) := (x.2 (-3)).toNat + (x.2 (-2)).toNat + (x.2 (-1)).toNat +
  (x.2 0).toNat + (x.2 1).toNat + (x.2 2).toNat + (x.2 3).toNat

def Within (x : X) (r : ℕ) := ∀ i : ℤ, r<i.natAbs → x.2 i=false

theorem unpack : ∀ a b c d e f g,
    tiny 0 (packed a b c d e f g) = (⟨0,[c,b,a],d,[e,f,g]⟩ : Tape 17) := by
  decide +kernel

theorem co (n : ℕ) : Int.ofNat n = (n:ℤ) := rfl

theorem normalized (x : X) (h : Within x 3) :
    view (tiny x.1 (mask x))=x := by
  have key : tiny x.1 (mask x) =
      (⟨x.1,[x.2 (-1),x.2 (-2),x.2 (-3)],x.2 0,[x.2 1,x.2 2,x.2 3]⟩ : Tape 17) :=
    congrArg (fun z : Tape 17 => {z with s := x.1})
      (unpack (x.2 (-3)) (x.2 (-2)) (x.2 (-1)) (x.2 0) (x.2 1) (x.2 2) (x.2 3))
  rw [key]
  refine Prod.ext rfl ?_
  funext i
  cases i with
  | negSucc j =>
    match j with
    | 0 | 1 | 2 => rfl
    | j+3 => exact (h _ (by omega)).symm
  | ofNat j =>
    match j with
    | 0 | 1 | 2 | 3 => rfl
    | j+4 => exact (h _ (by rw [co];omega)).symm

def dual (s : Fin 17) (a b : ℤ) : X := (s,fun i => decide (i=a ∨ i=b))

theorem twinView (s : Fin 17) (i j : Fin 13) :
    view (twin s i j)=dual s (i.val-6:ℤ) (j.val-6:ℤ) := by
  refine Prod.ext rfl ?_
  funext u
  cases u with
  | negSucc k =>
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 =>
      simp only [view,twin,dual,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,
        decide_eq_decide]; omega
    | k+6 =>
      change false=decide _
      exact (decide_eq_false (by omega)).symm
  | ofNat k =>
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
      simp only [view,twin,dual,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,
        decide_eq_decide,co]; omega
    | k+7 =>
      change false=decide _
      exact (decide_eq_false (by rw [co]; omega)).symm

def three : X := (3,fun i => decide (i= -4 ∨ i= -2 ∨ i=4))
def four : X := (0,fun i => decide (i= -3 ∨ i= -2 ∨ i=2 ∨ i=3))
def duo : X := dual 3 (-7) (-4)

def twoTape : Tape 17 := ⟨3,[false,false,false,true,false,false,true],false,zero 7 []⟩
def threeTape : Tape 17 := ⟨3,[false,true,false,true],false,[false,false,false,true]⟩

theorem exactPath {x y : Tape 17} {t : ℕ}
    (h : (iterate machine x t).map (fun z => equivalent z y)=some true) :
    run machine (view x) t=some (view y) := by
  obtain ⟨u,g,e⟩ := Option.map_eq_some_iff.mp h
  rw [←matchTape e]
  exact iterate_sound g

theorem pathTwo : run machine duo 212=some (view (lane 8 [])) := by
  have e : view twoTape=duo := by
    refine Prod.ext rfl ?_
    funext i
    cases i with
    | negSucc k =>
      match k with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
      | k+7 => exact (decide_eq_false (by omega)).symm
    | ofNat k =>
      have h : (view twoTape).2 (.ofNat k)=false := by
        cases k with
        | zero => rfl
        | succ k => exact allZero_zero 7 allZero_nil k
      rw [h]
      exact (decide_eq_false (by rw [co]; omega)).symm
  rw [←e]
  exact exactPath (by decide +kernel)

theorem pathThree : run machine three 47=some (view (lane 6 [])) := by
  have e : view threeTape=three := by
    refine Prod.ext rfl ?_
    funext i
    cases i with
    | negSucc k =>
      match k with
      | 0 | 1 | 2 | 3 => rfl
      | k+4 => exact (decide_eq_false (by omega)).symm
    | ofNat k =>
      match k with
      | 0 | 1 | 2 | 3 | 4 => rfl
      | k+5 => exact (decide_eq_false (by rw [co]; omega)).symm
  rw [←e]
  exact exactPath (by decide +kernel)

theorem fourNear : Within four 3 := by
  intro i h
  exact decide_eq_false (by omega)

theorem pathFour : run machine four 42=some (view (lane 6 [])) := by
  rw [←normalized four fourNear]
  exact exactPath (by decide +kernel)

end TM17.Next.Pocket
#print axioms TM17.Next.Pocket.pathTwo
#print axioms TM17.Next.Pocket.pathThree
#print axioms TM17.Next.Pocket.pathFour
