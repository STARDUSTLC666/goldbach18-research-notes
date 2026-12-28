import Window17
/-! At a long right block, a return through the counter can lengthen
that block without testing the next row. This file handles those orbits. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace TM17.Split.Orbit
open TM17.Guard

def tail7 := one 8 (zero 3 [])
def band (k : ℕ) (r : Bits) : Tape 17 :=
  R 14 (false::one k (false::tail7)) r

theorem bandView (u m : ℕ) : view (band (u+6) (zero (m+1) [])) = signal 7 (u+5) :=
  viewSignal 7 (u+5) allZero_nil (allZero_zero m allZero_nil)

/-- Repeated wrap at trial divisor one. -/
theorem wrapAll (s t : ℕ) (r : Bits) :
    Run (table none) (counter 0 0 s t tail7 r) (counter 0 0 (t+s) 0 tail7 r) := by
  induction t generalizing s with
  | zero => rw [Nat.zero_add]; exact Run.refl _
  | succ t ih =>
    rw [show t+1+s=t+(s+1) by omega]
    exact (Run.ofGo (wrap none 0 s t tail7 r)).trans (ih (s+1))

theorem endBand (s t : ℕ) (r : Bits) :
    Run (table none) (counter 0 0 s t tail7 r) (band (t+s+2) r) := by
  have g := found none 0 (t+s) tail7 r
  rw [Nat.zero_add] at g
  have d : Go (table none) 1 (gate (t+s+1) 0 tail7 r) (band (t+s+2) r) := by
    unfold gate
    rw [Nat.sub_zero]
    rfl
  exact (wrapAll s t r).trans (Run.ofGo (g.plus d))

theorem oddBand (t : ℕ) (ev : t%2=0) (r : Bits) :
    Run (table none) (counter 0 1 1 t tail7 r) (band (t+4) r) := by
  have a := count none 1 t 0 tail7 r
  rw [Nat.zero_add, show t%(1+1)=0 from ev] at a
  have b := retry none 0 0 (t+1) tail7 r
  have g := (a.plus b).plus (beginTrial none 0 (t+1) tail7 r)
  exact (Run.ofGo g).trans (endBand 1 (t+1) r)

theorem extraBand (u : ℕ) :
    Run (table none) (counter 0 0 1 (u+4) tail7 (true::zero 15 [])) (band (u+10) (zero 13 [])) := by
  have a := endBand 1 (u+4) (true::zero 15 [])
  have b : Go (table none) 5 (band (u+7) (true::zero 15 []))
      (counter 0 0 2 (u+6) tail7 (zero 13 [])) := rfl
  exact (a.trans (Run.ofGo b)).trans (endBand 2 (u+6) (zero 13 []))

variable {o : Hole} {x y : Tape 17}

def Hop (o : Hole) (x y : Tape 17) : Prop := ∃ n, 0<n ∧ Segment o n x y

theorem extend (g : Hop o x y) {w : Tape 17} (q : Run (table none) y w) : Hop o x w := by
  obtain ⟨m,l,b⟩ := g
  obtain ⟨n,d⟩ := q
  exact ⟨m+n,by omega,b.add (quiet o d)⟩

def leave (o : Hole) (x : Tape 17) := moveTape x (o.getD (false,false,0))

theorem bandHop (u : ℕ) (n : ℕ)
    (a : Go (table o) 1 (band (u+6) (zero 17 [])) (leave o (band (u+6) (zero 17 []))))
    (g : Go (table none) n (leave o (band (u+6) (zero 17 []))) y) :
    Hop o (band (u+6) (zero 17 [])) y := by
  exact ⟨1+n,by omega,bridge (-6) (by change true ≠ target.2 (-6); decide) g a⟩

theorem bandTwo (u : ℕ) (n : ℕ)
    (a : Go (table o) 1 (band (u+6) (zero 17 [])) x)
    (b : Go (table o) 1 x (leave o x)) (bit : (view x).2 (-1)=true)
    (g : Go (table none) n (leave o x) y) :
    Hop o (band (u+6) (zero 17 [])) y := by
  have h := atom a (-6) (by change true ≠ target.2 (-6); decide)
  have e := atom b (-1) (by rw [bit]; decide)
  exact ⟨1+1+n,by omega,(h.add e).add (quiet o g)⟩

theorem repeatBand (P : ℕ → Prop) (start : P 0)
    (h : ∀ u, P u → ∃ d m, Hop o (band (u+6) (zero 17 []))
      (band (u+6+d) (zero (m+1) [])) ∧ P (u+d)) :
    Safe o (signal 7 5) := by
  apply forever (P := fun c => ∃ u, P u ∧ c=signal 7 (u+5)) _ ⟨0,start,rfl⟩
  rintro _ ⟨u,p,rfl⟩
  obtain ⟨d,m,⟨n,l,g⟩,e⟩ := h u p
  refine ⟨_,_,n,bandView u 16,l,g,u+d,e,?_⟩
  rw [show u+6+d=u+d+6 by omega]
  exact bandView (u+d) m

end TM17.Split.Orbit
#print axioms TM17.Split.Orbit.repeatBand
#print axioms TM17.Split.Orbit.endBand
#print axioms TM17.Split.Orbit.oddBand
