import SparseTrap
/-! Reuse of the sparse representation and trial kernel. Here the
composite exit reads left first, and repairs right rejections for
arbitrary outside words. This controller does not solve the blank task. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace TM17.Sparse.Retreat
open Split (mark testTime)

def sweepCtrl (d : Bool) (c o u : Hole) : Ctrl :=
  ⟨(some (true,false,15),c),some (false,false,9),
   (some (false,d,9),some (false,false,2)),o,
   (some (false,false,15),some (true,true,14)),u⟩

abbrev controller := sweepCtrl false

variable (c o u : Hole) {a p q : ℕ}
abbrev machine := table (controller c o u)

theorem reset (d : Bool) (hp : 2≤p) (l r : Bits) :
    Go (table (sweepCtrl d c o u)) (2*p+1) (returnWord p l r) (focus (p-1) l r) := by
  obtain ⟨k,rfl⟩ : ∃ k,p=k+2 := ⟨p-2,by omega⟩
  have sweep := Go.sweepL (show act (table (sweepCtrl d c o u)) 15 false=some (false,false,15) from rfl)
    (k+2) (true::l) (true::r)
  have turn : Go (table (sweepCtrl d c o u)) 3 (L 15 (true::l) (zero (k+2) (true::r)))
      (R 1 (true::false::true::l) (zero k (true::r))) := rfl
  have home := Go.sweepR (show act (table (sweepCtrl d c o u)) 1 false=some (false,true,1) from rfl)
    k (true::false::true::l) (true::r)
  exact ((sweep.plus turn).plus home).time (by omega)

theorem shuttle (ha : a+1≤q) (p : ℕ) (l r : Bits) :
    Go (machine c o u) (q-a+3)
      (gate q (a+1) (zero (p+1) (true::l)) (true::r))
      (returnWord p l (zero (q+2) (true::true::r))) := by
  let x := zero (p+1) (true::l)
  let y := zero (a+1) (true::true::r)
  have start : Go (machine c o u) 1 (gate q (a+1) x (true::r))
      (L 9 (zero (q-a) (true::x)) y) := by
    unfold gate
    rw [show q-(a+1)+1=q-a by omega]
    rfl
  have slide := Go.sweepL (show act (machine c o u) 9 false=some (false,false,9) from rfl)
    (q-a) (true::x) y
  have finish : Go (machine c o u) 2 (L 9 (true::x) (zero (q-a) y))
      (returnWord p l (zero (q+2) (true::true::r))) := by
    unfold y zero
    rw [rep_add,show q-a+(a+1)=q+1 by omega]
    rfl
  exact ((start.plus slide).plus finish).time (by omega)

def cost (p q : ℕ) := testTime p + (q+2) + testTime q + (q-mark q+4) + (2*p+1)

theorem rightComposite (hp : p.Prime) (hq : 2≤q) (bad : ¬q.Prime) (l r : Bits) :
    Go (machine c o u) (cost p q) (pair p q l r) (pair (p-1) (q+1) l r) := by
  have path := right (controller c o u) hp hq l r
  have facts := (test (controller c o u) hq l r).1
  have nz : mark q ≠ 0 := fun eq => bad (facts.zero.mp eq)
  obtain ⟨a,eq⟩ : ∃ a,mark q=a+1 := ⟨mark q-1,by omega⟩
  have lt := facts.proper
  rw [eq] at path
  have back := shuttle c o u (a:=a) (q:=q) (by omega) p l r
  exact ((path.plus back).plus (reset c o u false hp.two_le _ _)).time (by unfold cost;omega)

theorem slideAny (ha : a+1≤p) (l r : Bits) :
    Go (table (sweepCtrl true c o u)) (a+5)
      (gate p (a+1) l r)
      (returnWord p l (false::r)) := by
  let M := table (sweepCtrl true c o u)
  let x := zero (p-(a+1)) (true::l)
  let y := true::r
  have h : Go M 1 (gate p (a+1) l r)
      (R 9 x (zero (a+2) y)) := rfl
  have g := Go.sweepR (show act M 9 false=some (false,true,9) from rfl) (a+2) x y
  have z : Go M 2 (R 9 (zero (a+2) x) y)
      (returnWord p l (false::r)) := by
    unfold x zero
    rw [rep_add,show a+2+(p-(a+1))=p+1 by omega]
    rfl
  exact ((h.plus g).plus z).time (by omega)

theorem leftComposite (hp : 2≤p) (bad : ¬p.Prime) (q : ℕ) (l r : Bits) :
    Go (table (sweepCtrl true c o u)) (testTime p + mark p + 2*p + 5)
      (pair p q l r) (pair (p-1) (q+1) l r) := by
  have path := left (sweepCtrl true c o u) hp q l r
  have facts := (test (sweepCtrl true c o u) hp l r).1
  have nz : mark p ≠ 0 := fun eq => bad (facts.zero.mp eq)
  obtain ⟨a,eq⟩ : ∃ a,mark p=a+1 := ⟨mark p-1,by omega⟩
  have lt := facts.proper
  rw [eq] at path
  exact ((path.plus (slideAny c o u (p:=p) (a:=a) (by omega) l (zero (q+1) (true::true::r)))).plus
    (reset c o u true hp _ _)).time (by omega)

theorem leftDrift (hp : 2≤p) (bad : ¬p.Prime) (q : ℕ) (r : Bits) :
    Drifts (machine c o u) (pair p q [] r) := by
  have path := left (controller c o u) hp q [] r
  have facts := (test (controller c o u) hp [] []).1
  have nz : mark p ≠ 0 := fun eq => bad (facts.zero.mp eq)
  obtain ⟨a,eq⟩ : ∃ a,mark p=a+1 := ⟨mark p-1,by omega⟩
  rw [eq] at path
  apply Drifts.before path
  let y := zero (a+1) (true::zero (q+1) (true::true::r))
  have h : Go (machine c o u) 1
      (gate p (a+1) [] (zero (q+1) (true::true::r)))
      (L 9 (zero (p-(a+1)+1) [true]) y) := rfl
  have g := Go.sweepL (show act (machine c o u) 9 false=some (false,false,9) from rfl)
    (p-(a+1)+1) [true] y
  apply Drifts.before (h.plus g)
  exact ⟨15,false,false,true::false::zero (p-(a+1)+1) y,0,rfl,2,rfl⟩

theorem startDrift (d : Bool) (s : Fin 17) :
    Drifts (table (sweepCtrl d c o u)) (vacant s) := by
  by_cases h : s=2
  · subst s;exact ⟨15,false,false,[true],0,rfl,1,rfl⟩
  by_cases dd : s=3
  · subst s;cases d
    · exact ⟨9,false,false,[false],0,rfl,1,rfl⟩
    · exact ⟨9,false,true,[false],0,rfl,2,rfl⟩
  by_cases j : s=9
  · subst s;exact ⟨9,false,d,[],0,rfl,0,by cases d <;> rfl⟩
  by_cases b : s=15
  · subst s;exact ⟨15,false,false,[],0,rfl,0,rfl⟩
  exact forcedStarts _ s h dd j b

abbrev straight := table (sweepCtrl true c o u)
def lateCost (n : ℕ) := testTime n + mark n + 2*n + 5

theorem fall (hp : 2≤p) (bad : ¬p.Prime) (l r : Bits) :
    Go (straight c o u) (lateCost p)
      (focus p l r) (focus (p-1) l (false::r)) := by
  have facts := test (sweepCtrl true c o u) hp l r
  have path : Go (straight c o u) (testTime p) (focus p l r)
      (gate p (mark p) l r) := by
    have h := facts.2
    unfold trial at h
    rw [show p-2+1=p-1 by omega] at h
    exact h
  have nz : mark p ≠ 0 := fun eq => bad (facts.1.zero.mp eq)
  obtain ⟨a,eq⟩ : ∃ a,mark p=a+1 := ⟨mark p-1,by omega⟩
  have lt := facts.1.proper
  rw [eq] at path
  exact ((path.plus (slideAny c o u (p:=p) (a:=a) (by omega) l r)).plus
    (reset c o u true hp l _)).time (by unfold lateCost;omega)

def stopped (p : ℕ) (l r : Bits) := L (k:=17) 4 (true::false::true::zero (p+1) (true::l)) (true::r)

theorem catchPrime (hp : p.Prime) (l r : Bits) :
    Go (straight c o u) (testTime p+4)
      (focus p l (false::false::true::r)) (stopped p l r) := by
  have facts := test (sweepCtrl true c o u) hp.two_le l (false::false::true::r)
  have path : Go (straight c o u) (testTime p) (focus p l (false::false::true::r))
      (gate p 0 l (false::false::true::r)) := by
    have h := facts.2
    unfold trial at h
    rw [show p-2+1=p-1 by have := hp.two_le;omega,facts.1.zero.mpr hp] at h
    exact h
  exact path.plus (show Go (straight c o u) 4 (gate p 0 l (false::false::true::r)) (stopped p l r) from rfl)

def stopCost (p q : ℕ) := testTime p + (q+2) + lateCost q + lateCost (q-1) + (testTime (q-2)+4)

theorem stop (hp : p.Prime) (hq : 4≤q) (bad : ¬q.Prime)
    (bad' : ¬(q-1).Prime) (good : (q-2).Prime) (l r : Bits) :
    Go (straight c o u) (stopCost p q) (pair p q l r)
      (stopped (q-2) (zero (p+1) (true::l)) r) := by
  let v := sweepCtrl true c o u
  have h := left v hp.two_le q l r
  rw [(test v hp.two_le l r).1.zero.mpr hp] at h
  let x := zero (p+1) (true::l)
  have first : Go (straight c o u) (testTime p + (q+2)) (pair p q l r) (focus q x (true::r)) := by
    have g := h.plus (rightEntry v p (q:=q) (by omega) l r)
    unfold trial at g
    rw [show q-2+1=q-1 by omega] at g
    exact g
  have second := first.plus (fall c o u (by omega) bad x (true::r))
  have third := second.plus (fall c o u (by omega) bad' x (false::true::r))
  exact third.plus (catchPrime c o u good x r)

theorem stopNow (p : ℕ) (l r : Bits) :
    step (straight c o u) (view (stopped p l r)) = none := by rfl

theorem fork98 (r : Bits) :
    Drifts (machine c o u) (pair 89 9 [] r) ∧
    Go (straight c o u) (stopCost 89 9) (pair 89 9 [] r)
      (stopped 7 (zero 90 [true]) r) := by
  constructor
  · have h := rightComposite c o u (p:=89) (q:=9) (by decide) (by decide) (by decide) [] r
    exact Drifts.before h (leftDrift c o u (p:=88) (by decide) (by decide) 10 r)
  · exact stop c o u (p:=89) (q:=9) (by decide) (by decide) (by decide) (by decide) (by decide) [] r

set_option maxRecDepth 12000
set_option maxHeartbeats 3500000

private theorem trial89 : testTime 89 = 406710 := by decide +kernel

theorem exact98 (l r : Bits) :
    Go (machine c o u) 407261 (pair 89 9 l r) (pair 88 10 l r) ∧
    Go (straight c o u) 407587 (pair 89 9 l r)
      (stopped 7 (zero 90 (true::l)) r) := by
  constructor
  · have h := rightComposite c o u (p:=89) (q:=9) (by decide) (by decide) (by decide) l r
    exact h.time (by unfold cost;rw [trial89];decide +kernel)
  · have h := stop c o u (p:=89) (q:=9) (by decide) (by decide) (by decide) (by decide) (by decide) l r
    exact h.time (by unfold stopCost;rw [trial89];decide +kernel)

end TM17.Sparse.Retreat
#print axioms TM17.Sparse.Retreat.rightComposite
#print axioms TM17.Sparse.Retreat.leftComposite
#print axioms TM17.Sparse.Retreat.leftDrift
#print axioms TM17.Sparse.Retreat.startDrift
#print axioms TM17.Sparse.Retreat.stop
#print axioms TM17.Sparse.Retreat.stopNow
#print axioms TM17.Sparse.Retreat.fork98
#print axioms TM17.Sparse.Retreat.exact98
