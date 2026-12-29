import Online19
/-! A prime pair starts a search of the odd number one less. It cannot
find a pair in this interval. The same exhaustion branch advances the row. -/
set_option autoImplicit false
namespace TM19.Online
open ZeroStart S

theorem send (k j : Nat) (l r : Bits) :
    Path watch (yes (k+3) (j+2) l (false::false::r))
      (settle k (j+1) l (block 2 r)) := by
  change Path watch ⟨K,false::block (j+1) (block (k+2) (false::l)),
    true::false::false::false::r⟩ _
  unfold block
  rw [pad_s true j]
  apply (goRight (show InstrOK K true (false,true,D) from ⟨rfl,rfl⟩) _ _).trans
  apply (goRight (show InstrOK D false (false,true,O) from ⟨rfl,rfl⟩) _ _).trans
  apply (goLeft (show InstrOK O false (true,false,P) from ⟨rfl,rfl⟩) _ _).trans
  apply (goLeft (show InstrOK P false (true,false,Q) from ⟨rfl,rfl⟩) _ _).trans
  apply (goLeft (show InstrOK Q false (false,false,E) from ⟨rfl,rfl⟩) _ _).trans
  apply (goLeft (show InstrOK E false (false,false,J) from ⟨rfl,rfl⟩) _ _).trans
  apply (goRight (show InstrOK J true (false,true,P) from ⟨rfl,rfl⟩) _ _).trans
  apply (goLeft (show InstrOK P false (true,false,Q) from ⟨rfl,rfl⟩) _ _).trans
  apply (slide j (false::block (k+2) (false::l)) (true::false::block 2 r)).trans
  rw [pad_append]
  exact cross k (j+1) l (block 2 r)

theorem pairs (q : Nat) (l r : Bits) (even : q%2=0) :
    Path watch ⟨Y,l,pad true q r⟩ ⟨Y,pad true q l,r⟩ := by
  induction q using Nat.strongRecOn generalizing l with
  | ind q ih =>
    match q with
    | 0 => exact ZeroStart.Path.refl _ _
    | 1 => contradiction
    | j+2 =>
      rw [pad_s true (j+1),pad_s true j,←pad_append true (j+1),←pad_append true j]
      apply (goRight (show InstrOK Y true (true,true,Z) from ⟨rfl,rfl⟩) _ _).trans
      apply (goRight (show InstrOK Z true (true,true,Y) from ⟨rfl,rfl⟩) _ _).trans
      exact ih j (by omega) _ (by omega)

theorem startGate (l r : Bits) :
    Path watch ⟨M,l,false::false::r⟩ ⟨Y,true::false::l,r⟩ :=
  ⟨2,rfl⟩

theorem gather (q : Nat) (l r : Bits) (even : q%2=0) :
    Path watch (settle 0 q l (block 2 r)) (point (q+3) 3 l r) := by
  change Path watch ⟨M,false::false::false::l,false::false::block (q+1) (block 2 r)⟩ _
  apply (startGate _ _).trans
  unfold block
  rw [←pad_append true q]
  apply (pairs q _ _ even).trans
  apply (goRight (show InstrOK Y true (true,true,Z) from ⟨rfl,rfl⟩) _ _).trans
  rw [←pad_s true q,pad_append]
  exact goLeft (show InstrOK Z false (false,false,M) from ⟨rfl,rfl⟩) _ _

theorem noOdd {n p q : Nat} (odd : n%2=1) (sz : p+q=n) (lo : 4≤q) :
    ¬ Window n p := by
  rintro ⟨i,j,u,v,a,b,e⟩
  have hi := odd_or_two' a
  have hj := odd_or_two' b
  omega

theorem auxiliary (p q : Nat) (l r : Bits) (hp : 3 ≤ p) (hq : 3 ≤ q)
    (odd : p%2=1) (even : Even (p+q)) :
    Path watch (yes p q l (false::false::r))
      (settle 0 (p+q-4) l (block 2 r)) := by
  have prep := send (p-3) (q-2) l r
  rw [show p-3+3=p by omega,show q-2+2=q by omega,show q-2+1=q-1 by omega] at prep
  apply prep.trans
  by_cases last : p=3
  · rw [show p-3=0 by omega,show p+q-4=q-1 by omega]
    exact ZeroStart.Path.refl _ _
  obtain ⟨m,hm⟩ := even
  have big : 5 ≤ p := by omega
  rw [show p-3=p-4+1 by omega]
  apply (next (p-4) (q-1) l (block 2 r)).trans
  rw [show p-4+2=p-2 by omega,show q-1+2=q+1 by omega]
  have a := sweep (p+q-1) (p-2) (q+1) l (block 2 r) (by omega) (by omega) (by omega)
  rcases a with ⟨_,back⟩|⟨i,j,u,v,x,y,e,_⟩
  · rwa [show p+q-1-3=p+q-4 by omega] at back
  · exact (noOdd (n:=p+q-1) (p:=p-2) (q:=q+1) (by omega)
      (by omega) (by omega) ⟨i,j,u,v,x,y,e⟩).elim

theorem grow (p q : Nat) (l r : Bits) (hp : 3 ≤ p) (hq : 3 ≤ q)
    (odd : p%2=1) (even : Even (p+q)) :
    Path watch (yes p q l (false::false::r)) (point (p+q-1) 3 l r) := by
  apply (auxiliary p q l r hp hq odd even).trans
  rw [show p+q-1=p+q-4+3 by omega]
  obtain ⟨m,hm⟩ := even
  exact gather (p+q-4) l r (by omega)
end TM19.Online
#print axioms TM19.Online.auxiliary
#print axioms TM19.Online.grow

namespace TM19.Online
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
    iter step (view x) t = (iter watch x t).map view := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (iter step _ t).bind step=((iter watch _ t).bind watch).map view
    rw [ih]
    cases iter watch x t with
    | none => rfl
    | some y => exact stepView y

theorem liftPath {x y : Zipper S} (p : Path watch x y) :
    Path step (view x) (view y) := by
  obtain ⟨t,e⟩ := p
  exact ⟨t,by rw [iterObserve,e];rfl⟩

def blank : Frame := (D, fun _ => false)
def row (n : ℕ) := view (point (n-3) 3 [] [])
def terminal (n : ℕ) := view (settle 0 (n-3) [] [false,false])

theorem openRow : iter step blank 2286 = some (row 12) := by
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

theorem finish (n : ℕ) (big : 6 ≤ n) (even : Even n) :
    ∃ t, Stops step (terminal n) t := by
  have par : (n-3+1)%2=0 := by
    obtain ⟨u,hu⟩ := even
    omega
  let l := [false,false,false]
  let r := [false,false,false]
  have go := (startGate l (pad true (n-3+1) r)).trans
    (pairs (n-3+1) (true::false::l) r par)
  obtain ⟨t,a⟩ := liftPath go
  exact ⟨t,_,a,rfl⟩
theorem visit (n : ℕ) (big : 6 ≤ n) (even : Even n) :
    (¬ HasPair n ∧ Path step (row n) (terminal n)) ∨
    (HasPair n ∧ Path step (row n) (row (n+2))) := by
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
theorem small {n : ℕ} (a : BadEven n) : 12 ≤ n := by
  obtain ⟨lo,⟨k,eq⟩,b⟩ := a
  by_contra! bad
  rcases (by omega : n=4 ∨ n=6 ∨ n=8 ∨ n=10) with rfl|rfl|rfl|rfl
  · exact b 2 2 (by decide) (by decide) rfl
  · exact b 3 3 (by decide) (by decide) rfl
  · exact b 3 5 (by decide) (by decide) rfl
  · exact b 3 7 (by decide) (by decide) rfl

theorem allRows :
    ((∃ t, Stops step blank t) ↔ ∃ k, BadEven (4+2*k)) ∧
    (∀ t, Stops step blank t → ∃ k, BadEven (4+2*k) ∧ k≤t) := by
  apply by_rows step blank (fun k => row (4+2*k)) (fun k => BadEven (4+2*k))
    4 2286 (fun _ b => by have := small b; omega) (by decide) openRow
  intro k hk
  have even : Even (4+2*k) := ⟨k+2,by omega⟩
  rcases visit (4+2*k) (by omega) even with ⟨no,t,p⟩|⟨good,go⟩
  · obtain ⟨u,v⟩ := finish (4+2*k) (by omega) even
    exact Or.inl ⟨(rowIndex k).mpr no,_,stop_join p v⟩
  · right
    refine ⟨fun b => (rowIndex k).mp b good,?_⟩
    rw [show 4+2*(k+1)=4+2*k+2 by omega]
    exact go.time_pos (distinct _ (by omega))

theorem blankGoal :
    ((∃ t, Stops step blank t) ↔ ∃ n, BadEven n) ∧
      (∀ t, Stops step blank t → ∃ n, BadEven n ∧ n ≤ 2*t+4) := by
  have ok (t : ℕ) (a : Stops step blank t) : ∃ n, BadEven n ∧ n ≤ 2*t+4 := by
    obtain ⟨k,b,le⟩ := allRows.2 t a
    exact ⟨_,b,by omega⟩
  refine ⟨⟨?_,?_⟩,ok⟩
  · rintro ⟨t,a⟩
    obtain ⟨n,b,_⟩ := ok t a
    exact ⟨n,b⟩
  · rintro ⟨n,b⟩
    have lo := small b
    obtain ⟨k,h⟩ := b.2.1
    have eq : 4+2*(k-2)=n := by omega
    exact allRows.1.mpr ⟨k-2,eq.symm ▸ b⟩
end TM19.Online
#print axioms TM19.Online.blankGoal
