import Grow64
/-! Closure of a regular family of two-sided tape descriptions.
Each edge reads one cell away from the head. The right stack begins at
the head, the left stack at its immediate left neighbour. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Goldbach18.Logic67
open Cross49 Patch60 Masks61 Change62 RMask64

abbrev Edges := ℕ → List (Bool × ℕ)
abbrev Live := Fin 18 → ℕ → ℕ → Prop

/-- The omitted infinite suffix consists of blanks. Demand a blank
self-loop at the end so the last node can always pop one more cell. -/
def Accept (E : Edges) : ℕ → Bits → Prop
  | i, [] => (false,i) ∈ E i
  | i, b::r => ∃ t, (b,t) ∈ E i ∧ Accept E t r

/-- A right move transfers the written cell to the left stack.
A left move places the old left neighbour over that cell on the right. -/
def Closed (A : Machine 18) (E : Edges) (D : Live) : Prop :=
  ∀ s i j, D s i j → ∀ b t, (b,t) ∈ E j →
    ∃ w d u, act A s b=some (w,d,u) ∧
      (if d then ∃ i', D u i' t ∧ (w,i) ∈ E i'
       else ∀ a i', (a,i') ∈ E i →
         ∃ j' k, D u i' j' ∧ (a,k) ∈ E j' ∧ (w,t) ∈ E k)

variable {A : Machine 18} {E : Edges} {D : Live} {s : Fin 18}
    {i j p q n : ℕ} {l r : Bits}

lemma Accept.pop (h : Accept E i l) :
    ∃ t, (l[0]?.getD false,t) ∈ E i ∧ Accept E t l.tail := by
  cases l with
  | nil => exact ⟨i,h,h⟩
  | cons _ _ => exact h

lemma Accept.pad (h : Accept E i l) : Accept E i (l ++ [false]) := by
  induction l generalizing i with
  | nil => exact ⟨i,h,h⟩
  | cons b l ih =>
    obtain ⟨t,edge,tail⟩ := h
    exact ⟨t,edge,ih tail⟩

lemma one_pad (n : ℕ) (r : Bits) : one n r ++ [false] = one n (r ++ [false]) := by
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg (List.cons true) ih

/-- Every represented configuration takes a concrete transition into
another represented configuration, even at the edge of a finite list. -/
theorem advance (cl : Closed A E D) (start : D s i j)
    (left : Accept E i l) (right : Accept E j r) :
    ∃ u i' j' l' r', D u i' j' ∧ Accept E i' l' ∧ Accept E j' r' ∧
      Go A 1 (R s l r) (R u l' r') := by
  obtain ⟨t,edge,tail⟩ := right.pop
  obtain ⟨w,d,u,move,ok⟩ := cl s i j start _ t edge
  cases d with
  | true =>
    obtain ⟨i',live,push⟩ := ok
    exact ⟨u,i',t,w::l,r.tail,live,⟨i,push,left⟩,tail,Go.stepR move l r.tail⟩
  | false =>
    obtain ⟨i',next,rest⟩ := left.pop
    obtain ⟨j',k,live,first,second⟩ := ok _ i' next
    exact ⟨u,i',j',l.tail,l[0]?.getD false::w::r.tail,live,rest,
      ⟨k,first,t,second,tail⟩,Go.stepL move l r.tail⟩

theorem walk (cl : Closed A E D) (start : D s i j)
    (left : Accept E i l) (right : Accept E j r) (m : ℕ) :
    ∃ u i' j' l' r', D u i' j' ∧ Accept E i' l' ∧ Accept E j' r' ∧
      Go A m (R s l r) (R u l' r') := by
  induction m with
  | zero => exact ⟨s,i,j,l,r,start,left,right,rfl⟩
  | succ m ih =>
    obtain ⟨_,_,_,_,_,d,a,b,x⟩ := ih
    obtain ⟨u,i',j',l',r',live,c,f,y⟩ := advance cl d a b
    exact ⟨u,i',j',l',r',live,c,f,x.plus y⟩

variable {k : ℕ} {M : Machine k} {e : Fin 18 → Fin k} {z : Fin k}

/-- The entry path may use transitions outside the closed family. -/
theorem rejectFrom (h : Extends A M e) (hp : 1≤p) (hq : 2≤q) (odd : Terminates p q)
    (cl : Closed A E D) (start : D s i j) (left : Accept E i l) (right : Accept E j r)
    (enter : run M (pair (e 14) p q) n=some (lift e (view (R s l r)))) :
    ¬Valid M (e 14) z := by
  intro v
  obtain ⟨m,t,_,halt⟩ := upper v hp hq odd
  obtain ⟨u,_,_,l',r',_,_,_,path⟩ := walk cl start left right (m+1)
  have longer : run M (pair (e 14) p q) (n+(m+1))=some (lift e (view (R u l' r'))) := by
    rw [run_add,enter]
    exact h.run (iterate_sound path)
  obtain ⟨_,bound,_⟩ := after (v.stops t) halt longer
  omega

theorem reject (h : Extends A M e) (hp : 1≤p) (hq : 2≤q) (odd : Terminates p q)
    (cl : Closed A E D) (start : D 14 i j)
    (left : Accept E i []) (right : Accept E j (one (p+1) (false::one (q+1) []))) :
    ¬Valid M (e 14) z := by
  have r' := right.pad
  rw [one_pad,List.cons_append,one_pad,List.nil_append] at r'
  apply rejectFrom (n:=0) h hp hq odd cl start left.pad r'
  change some (pair (e 14) p q)=some (lift e (view (pairTape 14 p q [] [])))
  rw [view_pairTape allZero_nil allZero_nil]
  rfl

end Goldbach18.Logic67
#print axioms Goldbach18.Logic67.advance
#print axioms Goldbach18.Logic67.walk
#print axioms Goldbach18.Logic67.rejectFrom
#print axioms Goldbach18.Logic67.reject
