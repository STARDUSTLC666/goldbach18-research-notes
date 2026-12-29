import BootH
import Advance
/-! Raw two-way tape and ordinary stopping at the missing transition. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace TM100.Flip
open ZeroStart S
abbrev Frame := S × (ℤ → Bool)
def view (x : Zipper S) : Frame := (x.state,cells x.back x.fore)
def step (x : Frame) : Option Frame :=
  (prog x.1 (x.2 0)).map fun (w,d,q) =>
    let shift : Int := if d then 1 else -1
    (q, fun i =>
      let j := i + shift
      if j=0 then w else x.2 j)

theorem stepView (x : Zipper S) :
    step (view x) = (tick prog x).map view := by
  rcases x with ⟨s,l,r⟩
  have center : cells l r 0 = front r := List.headD_eq_getD.symm
  simp only [view, step, center, tick]
  cases prog s (front r) with
  | none => rfl
  | some a =>
    rcases a with ⟨w,d,q⟩
    cases d
    · exact congrArg some (Prod.ext rfl (funext (fun i => (move_l l r w i).symm)))
    · exact congrArg some (Prod.ext rfl (funext (fun i => (move_r l r w i).symm)))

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

theorem liftPath {x y : Zipper S} (p : Path go x y) :
    Path step (view x) (view y) := by
  obtain ⟨t,e⟩ := p
  exact ⟨t,by rw [iterObserve,e];rfl⟩

def blank : Frame := (H, fun _ => false)
def row (n : ℕ) := view (point (n-4) 4 [] [])
def terminal (n : ℕ) := view ⟨X,false::pad true (n-3+1+1) [false,false,false,false],[false,false]⟩

theorem openRow : iter step blank 246 = some (row 8) := by
  have zero : view (seed H) = blank := by
    refine Prod.ext rfl (funext fun i => ?_)
    cases i <;> rfl
  rw [←zero, iterObserve, boot]
  apply congrArg some
  refine Prod.ext rfl (funext fun i => ?_)
  cases i with
  | negSucc k => exact SameBits.extend [true,true,false,false,false,false] 2 k
  | ofNat k => exact (SameBits.extend [true,false,true,true,true] 1 k).symm

theorem padRow (n : ℕ) :
    view (point (n-4) 4 [] [false,false])=row n := by
  refine Prod.ext rfl (funext fun i => ?_)
  cases i with
  | negSucc k => rfl
  | ofNat k =>
    let a := (point (n-4) 4 [] []).fore
    exact SameBits.extend a 2 k


theorem finalStep (n : ℕ) (big : 8 ≤ n) (ev : Even n) :
    Path step (view (edge (n-3+1) [] [false,false])) (terminal n) := by
  obtain ⟨k,h⟩ := ev
  have odd : parity (n-3+1+1)=R := by
    unfold parity
    split
    · omega
    rfl
  unfold edge
  rw [odd]
  exact liftPath (ZeroStart.Path.step rfl)

theorem halted (n : ℕ) : step (terminal n) = none := rfl

/-- At 8 and above a representation with second summand 3 is covered
by its reflection. Both summands are at least 3. -/
theorem covers (n : ℕ) (big : 8 ≤ n) (even : Even n) :
    HasPair n ↔ Window n (n-4) := by
  constructor
  · rintro ⟨p,q,hp,hq,sum⟩
    have b := thirds (by omega : 6 ≤ n) even hp hq sum
    by_cases last : q=3
    · exact ⟨q,p,b.2.1,by omega,hq,hp,by omega⟩
    exact ⟨p,q,b.1,by omega,hp,hq,sum⟩
  · rintro ⟨p,q,_,_,hp,hq,sum⟩
    exact ⟨p,q,hp,hq,sum⟩

theorem visit (n : ℕ) (big : 8 ≤ n) (even : Even n) :
    (¬ HasPair n ∧ Path step (row n) (terminal n)) ∨
    (HasPair n ∧ Path step (row n) (row (n+2))) := by
  have a := sweep n (n-4) 4 [] [false,false] (by omega) (by omega) (by omega)
  unfold row
  rw [← show view (point (n-4) 4 [] [false,false]) = view (point (n-4) 4 [] []) from padRow n]
  rcases a with ⟨no,fail⟩ | ⟨p,q,lo,_,hp,hq,sum,path⟩
  · left
    exact ⟨mt (covers n big even).mp no,(liftPath (fail.trans (gather _ _ _))).trans
      (finalStep _ big even)⟩
  · right
    have b := thirds (by omega : 6 ≤ n) even hp hq sum
    refine ⟨⟨p,q,hp,hq,sum⟩,?_⟩
    have go := grow p q [] [] lo b.2.1 b.2.2.1 (by rw [sum];exact even)
    rw [show n+2-4=p+q-2 by omega]
    exact liftPath (path.trans go)

theorem distinct (n : ℕ) (big : 8 ≤ n) : row n ≠ row (n+2) := by
  intro e
  have eq := congrArg (fun y : Frame => y.2 (.negSucc (n-6))) e
  change (pad true (n-4-1) [false,false,false,false]).tail.getD (n-6) false =
    (pad true (n+2-4-1) [false,false,false,false]).tail.getD (n-6) false at eq
  rw [show n-4-1=n-6+1 by omega,show n+2-4-1=(n-6+2)+1 by omega,
    pad_s,pad_s true (n-6+2)] at eq
  simp only [List.tail_cons,pad] at eq
  simp [List.getD, List.getElem?_append] at eq
end TM100.Flip
#print axioms TM100.Flip.finalStep
#print axioms TM100.Flip.openRow
#print axioms TM100.Flip.visit
