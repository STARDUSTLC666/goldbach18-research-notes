import Sound67
import Result66
/-! Coverage proof for a list of partial tables and a list of bitmasks. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
namespace Goldbach18.Hits67
open Masks61 Cross49 Four62 Graph63 Count64 Cuts64 Rows65 Check67 Finset

def marks (D : List Cert) (u : Quad) :=
  Sets66.bitsOf D (fun d => RMask64.mask d.cube u)

def covers (D : List Cert) (R : Rows) := R.all fun u => (u.2 &&& marks D u.1) == u.2

variable {s : Start} {D : List Cert} {R : Rows} {w : Word} {z : Fin 18}

theorem absent (ok : D.all (Check67.verify s)=true) (a : covers D R=true) :
    Rejects s R := by
  rintro w z h ⟨u,x,p,t⟩
  have e : u.2 &&& marks D u.1 = u.2 := eq_of_beq (List.all_eq_true.mp a _ x)
  have m : (marks D u.1).testBit (w 34).val=true := by
    have b := congrArg (fun n => Nat.testBit n (w 34).val) e
    change (u.2 &&& marks D u.1).testBit (w 34).val = u.2.testBit (w 34).val at b
    rwa [Nat.testBit_and,t,Bool.true_and] at b
  rw [←p] at m
  unfold marks at m
  obtain ⟨d,mem,v⟩ := Sets66.hit.mp m
  exact Check67.sound (s:=s) (w:=w) (d:=d) (List.all_eq_true.mp ok _ mem) h v

theorem reject (b : Rejects s R) (h : w ∈ realized s R) :
    ¬Valid (machine w) 14 z := b (entry.mp h).1 (entry.mp h).2

theorem size {m : ℕ} (a : s≠.one) (t : (keys R).Nodup) (b : tally R=m) :
    (realized s R).card=m := by
  have e := congrArg Finset.card (realize_image a R)
  rw [List.toFinset_card_of_nodup (expand_nodup t),expand_length,b,
    card_image_of_injOn] at e
  · exact e
  intro w hw v hv g
  apply Four62.inject (s:=s) (mem_filter.mp hw).1 (mem_filter.mp hv).1
  exact congrArg (fun u : Digit × Quad =>
    (u.1,(((u.2.1,u.2.2.1),u.2.2.2.1),u.2.2.2.2))) g

theorem inside {A : Net} {n : ℕ} (h : DropCheck s .all A (keys R) n) :
    realized s R ⊆ Join63.accepted s (part s .all A) :=
  (realizedSub s R).trans h.accepted

theorem join {D E : List Cert} (d : D.all (Check67.verify s)=true)
    (e : E.all (Check67.verify s)=true) : (D++E).all (Check67.verify s)=true := by
  rw [List.all_append,d,e];rfl

end Goldbach18.Hits67
#print axioms Goldbach18.Hits67.absent
#print axioms Goldbach18.Hits67.reject
#print axioms Goldbach18.Hits67.size
#print axioms Goldbach18.Hits67.inside
#print axioms Goldbach18.Hits67.join
