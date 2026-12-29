import TraceAnchor
import Shortcut
/-! Only write and move are observed. Read bits follow from the blank start. -/
set_option autoImplicit false
set_option maxHeartbeats 11000000
set_option maxRecDepth 12000
namespace TM17.Trace93

def ink {k : ℕ} (m : Machine k) (s : Fin k) (i : ℕ) :=
  (run m (blank s) i).bind fun c =>
    (act m c.1 (c.2 0)).map fun u => (u.1,u.2.1)

def Begins (m : Machine 17) (s : Fin 17) :=
  ∀ i, i<207 → ink m s i=some (writeBit (17+i),direction (17+i))

def canvas : ℕ → Tape 17
  | 0 => vacant 0
  | i+1 => moveTape (canvas i) (writeBit (17+i),direction (17+i),0)

def state (m : Machine 17) (s : Fin 17) (i : ℕ) :=
  ((run m (blank s) (i-17)).getD (blank s)).1

theorem scans : ∀ i : Fin 207, (canvas i.val).here=readBit (17+i.val) := by decide +kernel

variable {s : Fin 17} {m : Machine 17} {q : Q} {n : ℕ}

theorem alignStep (h : Begins m s) {i : ℕ} (l : i<207)
    (v : run m (blank s) i=some (state m s (17+i), (view (canvas i)).2)) :
    run m (blank s) (i+1)=some (state m s (17+(i+1)), (view (canvas (i+1))).2) ∧
    act m (state m s (17+i)) (readBit (17+i)) =
      some (writeBit (17+i),direction (17+i),state m s (17+i+1)) := by
  have a := h i l
  unfold ink at a
  rw [v,Option.bind_some] at a
  change Option.map _ (act m (state m s (17+i)) (canvas i).here)=_ at a
  obtain ⟨⟨w,d,r⟩,b,z⟩ := Option.map_eq_some_iff.mp a
  change (w,d)=(writeBit (17+i),direction (17+i)) at z
  cases z
  have stepEq : run m (blank s) (i+1)=some (r,(view (canvas (i+1))).2) := by
    change (run m (blank s) i).bind (step m)=_
    rw [v, Option.bind_some, canvas, moveTape_view]
    unfold step
    change Option.map _ (act m (state m s (17+i)) (canvas i).here)=_
    rw [b]
    rfl
  have sr : state m s (17+i+1)=r := by
    rw [state,show 17+i+1-17=i+1 by omega,stepEq]
    rfl
  rw [←Nat.add_assoc,sr,←scans ⟨i,l⟩]
  exact ⟨stepEq,b⟩

theorem follows (h : Begins m s) : Consistent m (state m s) := by
  have live (i : ℕ) (hi : i≤207) :
      run m (blank s) i=some (state m s (17+i),(view (canvas i)).2) := by
    induction i with
    | zero =>
      change some (blank s)=some (s,(view (vacant (0:Fin 17))).2)
      rw [view_vacant];rfl
    | succ i ih => exact (alignStep h (by omega) (ih (by omega))).1
  intro j lo hi
  obtain ⟨i,rfl⟩ : ∃ i, j=17+i := ⟨j-17,by omega⟩
  exact (alignStep h (by omega) (live i (by omega))).2

def model (b : Bool) := if b then silent else stop

def rename (u : Fin 17 → Fin 17) (m r : Machine 17) :=
  ∀ s a, act m (u s) a = (act r s a).map fun z => (z.1,z.2.1,u z.2.2)

def Slot (s : Fin 17) (b : Bool) := s=16 ∧ b=true

def evidence (b : Bool) (s : Fin 17) (a : Bool) (t : Fin 207) :=
  let i := t.val
  pattern b i=s.val ∧ readBit (17+i)=a ∧
    ∃ j : Fin 17, pattern b (i+1)=j.val ∧
      act (model b) s a=some (writeBit (17+i),direction (17+i),j)

theorem allSlots : ∀ b s a, Slot s a ∨ ∃ t, evidence b s a t := by
  unfold evidence Slot
  decide +kernel

theorem origin : ∀ b, pattern b 0=4 := by decide +kernel
theorem absent : ∀ b, act (model b) 16 true=none := by decide +kernel


theorem covers {u : Fin 17 → Fin 17} {b : Bool} (h : Consistent m q)
    (fit : Fits (put u q) b 208) (z : Fin 17) (a : Bool) (ok : ¬Slot z a) :
    ∃ v d t, act (model b) z a=some (v,d,t) ∧ act m (u z) a=some (v,d,u t) := by
  obtain ⟨i,e⟩ := (allSlots b z a).resolve_left ok
  obtain ⟨pe,re,t,te,eq⟩ := e
  have atZ := fit i.val (by omega)
  have atT := fit (i.val+1) (by omega)
  rw [pe] at atZ
  rw [te] at atT
  simp only [put,dite_eq_right (by omega : ¬17+i.val<17),dite_eq_left z.isLt] at atZ
  simp only [put,dite_eq_right (by omega : ¬17+(i.val+1)<17),dite_eq_left t.isLt] at atT
  refine ⟨_,_,t,eq,?_⟩
  have r := h (17+i.val) (by omega) (by omega)
  rw [atZ,re,Nat.add_assoc,atT] at r
  exact r

theorem classification (h : Begins m s) (missing : ∃ v a, act m v a=none) :
    ∃ (u : Fin 17 → Fin 17) (b : Bool), Function.Bijective u ∧ s=u 4 ∧ rename u m (model b) := by
  have g := follows h
  obtain ⟨u,b,bij,fit⟩ := classifyWord g missing
  have startAt : s=u 4 := by
    have a := fit 0 (by decide)
    rw [origin] at a
    exact a
  obtain ⟨v,c,eq⟩ := missing
  obtain ⟨z,rfl⟩ := bij.2 v
  have hole : Slot z c := by
    by_contra bad
    obtain ⟨_,_,_,_,r⟩ := covers g fit z c bad
    rw [eq] at r
    contradiction
  obtain ⟨rfl,rfl⟩ := hole
  refine ⟨u,b,bij,startAt,?_⟩
  intro i a
  by_cases k : Slot i a
  · obtain ⟨rfl,rfl⟩ := k
    rw [eq,absent]
    rfl
  · obtain ⟨v,d,t,e,r⟩ := covers g fit i a k
    rw [r,e]
    rfl

end TM17.Trace93
#print axioms TM17.Trace93.classification
