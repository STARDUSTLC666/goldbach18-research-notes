import Odd
import Start
import States
/-! From blank tape to the actual row transitions. Only the observer
can stop. This auxiliary stopping relation lets us prove no earlier
state word could have fired, all the way back to time zero. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace TM16.Bridge
open ZeroStart S
open Classical in
noncomputable def observe (x : Frame) : Option Frame :=
  if signal x then none else step x

theorem observed (x : Frame) : observe x=none ↔ signal x := by
  unfold observe
  split
  · simp_all
  · simp_all [live]

theorem stepObserve (x : Zipper S) :
    observe (view x)=(watch x).map view := by
  unfold observe watch
  by_cases a : alarm x=true
  · simp [a,(signalView x).mpr a]
  · simp [a,mt (signalView x).mp a,stepView]

theorem iterObserve (x : Zipper S) (t : ℕ) :
    iter observe (view x) t = (iter watch x t).map view := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (iter observe _ t).bind observe=((iter watch _ t).bind watch).map view
    rw [ih]
    cases iter watch x t with
    | none => rfl
    | some y => exact stepObserve y

theorem liftPath {x y : Zipper S} (p : Path watch x y) :
    Path observe (view x) (view y) := by
  obtain ⟨t,e⟩ := p
  exact ⟨t,by rw [iterObserve,e];rfl⟩

def blank : Frame := (D, fun _ => false)
def row (n : ℕ) := view (point (n-3) 3 [] [])
def terminal (n : ℕ) := view (settle 0 (n-3) [] [false,false])

theorem openRow : iter observe blank 2286 = some (row 12) := by
  have zero : view (seed D) = blank := by
    refine Prod.ext rfl (funext fun i => ?_)
    cases i <;> rfl
  rw [←zero, iterObserve, boot]
  apply congrArg some
  refine Prod.ext rfl (funext fun i => ?_)
  cases i with
  | negSucc k => rfl
  | ofNat k => exact (SameBits.extend [true,false,true,true] 1 k).symm

theorem padRow (n : ℕ) :
    view (point (n-3) 3 [] [false,false])=row n := by
  refine Prod.ext rfl (funext fun i => ?_)
  cases i with
  | negSucc k => rfl
  | ofNat k =>
    let a := (point (n-3) 3 [] []).fore
    exact SameBits.extend a 2 k

theorem failureSignal (n : ℕ) (big : 6≤n) (even : Even n) :
    signal (terminal n) := by
  apply (signalView _).mpr
  change alarm ⟨M,[false,false,false],false::false::block (n-3+1) [false,false]⟩=true
  unfold block
  rw [pad_s,alarm,show ones (pad true (n-3) [false,false,false])=n-3 from countBlock _ _,decide_eq_true_eq]
  obtain ⟨m,hm⟩ := even
  omega

theorem visit (n : ℕ) (big : 6 ≤ n) (even : Even n) :
    (¬ HasPair n ∧ Path observe (row n) (terminal n)) ∨
    (HasPair n ∧ Path observe (row n) (row (n+2))) := by
  have a := sweep n (n-3) 3 [] [false,false] (by omega) (by omega) (by omega)
  unfold row
  rw [← show view (point (n-3) 3 [] [false,false]) = view (point (n-3) 3 [] []) from padRow n]
  rcases a with ⟨no,fail⟩ | ⟨p,q,lo,_,hp,hq,sum,path⟩
  · left
    refine ⟨?_,liftPath fail⟩
    rintro ⟨p,q,hp,hq,sum⟩
    have b := thirds big even hp hq sum
    exact no ⟨p,q,b.1,by omega,hp,hq,sum⟩
  · right
    have b := thirds big even hp hq sum
    refine ⟨⟨p,q,hp,hq,sum⟩,?_⟩
    have go := grow p q [] [] lo b.2.1 b.2.2.1 (by rw [sum];exact even)
    rw [show n+2-3=p+q-1 by omega]
    exact liftPath (path.trans go)

theorem distinct (n : ℕ) (big : 6 ≤ n) : row n ≠ row (n+2) := by
  intro e
  have eq := congrArg (fun y : Frame => y.2 (.negSucc (n-5))) e
  change (pad true (n-3-1) [false,false,false,false]).tail.getD (n-5) false =
    (pad true (n+2-3-1) [false,false,false,false]).tail.getD (n-5) false at eq
  rw [show n-3-1=n-5+1 by omega,show n+2-3-1=(n-5+2)+1 by omega,
    pad_s,pad_s true (n-5+2)] at eq
  simp only [List.tail_cons,pad] at eq
  simp [List.getD, List.getElem?_append] at eq
end TM16.Bridge
#print axioms TM16.Bridge.openRow
#print axioms TM16.Bridge.visit
