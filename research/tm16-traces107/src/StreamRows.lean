import StreamSim
/-! Each row advances to the following row, also in the counterexample branch. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace QuickStream
open ZeroStart ZeroStart.Glory ZeroStart.Ascent ZeroStart.Ascent.S

def entry (n : Nat) (l r : Bits) : Z :=
  ⟨G,pad true (n-5) (pad false 4 l),true::true::false::true::false::r⟩
def line (n : Nat) := pic (entry n [] [])
def start : X := (0,fun _ => false)
def report (n : Nat) : X := pic (settle 0 (n-3) [] [false,false])

theorem enter (n : Nat) (big : 8≤n) (l r : Bits) :
    iter old (point (n-2) 2 l r) 2 = some (entry n l r) := by
  unfold point trial
  rw [show n-2-2+1 = (n-5)+1+1 by omega]
  change iter old ⟨B,pad true (n-5+1+1) (pad false 4 l),false::true::false::r⟩ 2 = _
  rw [pad_s,pad_s]
  rfl

theorem linePad (n i j : Nat) :
    pic (entry n (pad false i []) (pad false j [])) = line n := by
  have zeros (a : Nat) : SameBits (pad false a []) [] := by
    unfold pad
    rw [List.append_nil]
    exact SameBits.zeros a
  refine Prod.ext rfl (funext (fun k => ?_))
  cases k with
  | negSucc k =>
    exact SameBits.prepend (SameBits.prepend (zeros i) [false,false,false,false])
      (List.replicate (n-5) true) k
  | ofNat k =>
    exact SameBits.prepend (zeros j) [true,true,false,true,false] k

theorem firstLine : ∃ d, 2≤d ∧ Quiet start (line 8) d := by
  let z : Z := ⟨G,[true,true,true,false,false,false,false],[true,true,false,true]⟩
  have h : iter old (seed C) (177+2) = some z :=
    followed boot (show iter old started 2 = some z from rfl)
  obtain ⟨d,q,_⟩ := compressed _ _ _ (by unfold safe; decide) (by unfold cutState; decide) h
  have a : pic (seed C)=start := by
    refine Prod.ext rfl ?_
    funext i
    cases i <;> simp [pic,seed,cells,start]
  have b : pic z=line 8 := by
    refine Prod.ext rfl (funext (fun i => ?_))
    cases i with
    | negSucc k => rfl
    | ofNat k => exact (SameBits.extend [true,true,false,true] 1).symm k
  rw [a,b] at q
  refine ⟨d,?_,q⟩
  by_contra! hd
  have e := congrArg Prod.fst q.1
  interval_cases d
  · exact (by decide : (0:Fin 16)≠6) e
  · exact (by decide : (5:Fin 16)≠6) e

theorem entrySafe (n : Nat) (l r : Bits) : safe (entry n l r) := by
  constructor <;> intro h <;> change G=_ at h <;> contradiction

theorem entryCut (n : Nat) (l r : Bits) : cutState (entry n l r) := by
  constructor <;> intro h <;> change G=_ at h <;> contradiction

theorem distinctLine (n : Nat) (big : 8 ≤ n) : line n ≠ line (n+2) := by
  intro e
  have h := congrArg (fun x : X => x.2 (Int.negSucc (n-5))) e
  change (pad true (n-5) [false,false,false,false]).getD (n-5) false =
    (pad true (n+2-5) [false,false,false,false]).getD (n-5) false at h
  rw [show n+2-5=n-5+2 by omega,boundary,inside] at h
  contradiction

theorem shiftCut {x y z w : Z} (a : iter old x 2=some z) (b : iter old y 2=some w)
    (p : Path old x y) : Path old z w := by
  obtain ⟨d,h⟩ := p
  have v := followed h b
  rw [Nat.add_comm,iter_add,a] at v
  exact ⟨d,v⟩

theorem succeed (n : Nat) (big : 8≤n)
    (p : Path old (point (n-2) 2 [] [false,false]) (point n 2 [] [])) :
    ∃ d, Quiet (line n) (line (n+2)) d := by
  have e := enter (n+2) (by omega) [] []
  rw [Nat.add_sub_cancel] at e
  obtain ⟨d,h⟩ := shiftCut (enter n big [] [false,false]) e p
  obtain ⟨u,q,_⟩ := compressed d _ _ (entrySafe _ _ _) (entryCut _ _ _) h
  rw [show pic (entry n [] [false,false]) = line n from linePad n 0 2] at q
  exact ⟨u,q⟩

theorem exhausted (n : Nat) (big : 8≤n)
    (p : Path old (point (n-2) 2 [] [false,false]) (settle 0 (n-3) [] [false,false])) :
    ∃ d, Quiet (line n) (report n) d := by
  obtain ⟨d,h⟩ := p
  match d with
  | 0 =>
    have hz := congrArg Zipper.state (Option.some.inj h)
    exact absurd hz (show B≠O by decide)
  | 1 =>
    have hz := congrArg Zipper.state (Option.some.inj h)
    exact absurd hz (show C≠O by decide)
  | t+2 =>
    rw [Nat.add_comm,iter_add,enter n big] at h
    have cy : cutState (settle 0 (n-3) [] [false,false]) := by
      constructor <;> intro e <;> change O=_ at e <;> contradiction
    obtain ⟨u,q,_⟩ := compressed t _ _ (entrySafe _ _ _) cy h
    rw [show pic (entry n [] [false,false]) = line n from linePad n 0 2] at q
    exact ⟨u,q⟩

theorem reportAlarm (n : Nat) : alarm (report n) := ⟨rfl,rfl,rfl⟩

theorem reportStep (n : Nat) (big : 8≤n) : go (report n) = pic (afterBit n) := by
  let z := block (n-2) [false,false]
  have h : report n = pic ⟨M,pad false 5 [],false::false::z⟩ := by
    refine Prod.ext rfl (funext (fun i => ?_))
    cases i with
    | negSucc i => exact ((SameBits.zeros 3).trans (SameBits.zeros 5).symm) i
    | ofNat i =>
      change (false::false::block (n-3+1) [false,false]).getD i false = _
      rw [show n-3+1=n-2 by omega]
      rfl
  rw [h]
  exact move M (pad false 5 []) (false::false::z) (false,true,B) rfl

theorem resume (n : Nat) (big : 8≤n) (ev : Even n) :
    ∃ d, Quiet (go (report n)) (line (n+2)) d := by
  have e := enter (n+2) (by omega) [false] [false]
  rw [Nat.add_sub_cancel] at e
  obtain ⟨d,h⟩ := (restart n big ev).trans ⟨2,e⟩
  have sa : safe (afterBit n) := by
    constructor <;> intro a <;> change B=_ at a <;> contradiction
  obtain ⟨u,q,_⟩ := compressed d _ _ sa (entryCut _ _ _) h
  rw [show pic (entry (n+2) [false] [false]) = line (n+2) from linePad _ 1 1] at q
  rw [reportStep n big]
  exact ⟨u,q⟩

end QuickStream
#print axioms QuickStream.firstLine
#print axioms QuickStream.resume
