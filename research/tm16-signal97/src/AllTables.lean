import AtlasRun
import Prefix203Compare
import Prefix203Distinct
/-! Recover every transition from the slot positions in the trace.
A table with an undefined instruction is uniquely determined up to its
state names by one of the 24 representatives and its starting state. -/
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 17000
namespace TM17.Atlas
open Bound16 (readBit writeBit direction Missing Agrees)
open Prefix203 (machine)

def index (b : Fin 48) : Fin 24 := ⟨b.val%24, Nat.mod_lt _ (by decide)⟩
def perm (b : Fin 48) (s : Fin 16) :=
  if b.val<24 then s else if s=14 then (15 : Fin 16) else if s=15 then 14 else s

theorem inverse : ∀ b s, perm b (perm b s)=s := by decide +kernel
theorem origin : ∀ b : Fin 48, pattern b.val 0 = (perm b 6).val := by decide +kernel

def token (b : Fin 48) (s : Fin 16) (a : Bool) :=
  let i := sample b.val (2*s.val + if a then 1 else 0)
  match act (machine (index b)) s a with
  | none => true
  | some (w,d,z) =>
    decide (i<193 ∧ pattern b.val i=(perm b s).val ∧ readBit (16+i)=a ∧
      writeBit (16+i)=w ∧ direction (16+i)=d ∧ pattern b.val (i+1)=(perm b z).val)

theorem tokens : ∀ b s a, token b s a = true := by
  unfold token
  decide +kernel

theorem uniqueSlot : ∀ (i : Fin 24) (a c : Fin 16) (b d : Bool),
    act (machine i) a b=none → act (machine i) c d=none → a=c ∧ b=d := by
  decide +kernel

def rename (u : Fin 16 → Fin 16) (m r : Machine 16) :=
  ∀ s a, act m (u s) a = (act r s a).map fun z => (z.1,z.2.1,u z.2.2)

variable {m : Machine 16} {u : Fin 16 → Fin 16} {b : Fin 48} {q : Q}
theorem covers (h : Consistent m q) (fit : Fits (put u q) b.val 194)
    {s j : Fin 16} {a w d : Bool}
    (v : act (machine (index b)) s a=some (w,d,j)) :
    act m (u (perm b s)) a=some (w,d,u (perm b j)) := by
  have t := tokens b s a
  unfold token at t
  rw [v] at t
  let i := sample b.val (2*s.val + if a then 1 else 0)
  change decide (i<193 ∧ _) = true at t
  rw [decide_eq_true_eq] at t
  obtain ⟨hi,ps,ra,ww,dd,pj⟩ := t
  have atS := fit i (by omega)
  have atJ := fit (i+1) (by omega)
  rw [ps] at atS
  rw [pj] at atJ
  simp only [put,dite_eq_right (by omega : ¬16+i<16),
    dite_eq_left (perm b s).isLt] at atS
  simp only [put,dite_eq_right (by omega : ¬16+(i+1)<16),
    dite_eq_left (perm b j).isLt] at atJ
  have e := h (16+i) (by omega) (by omega)
  rw [atS,ra,ww,dd,Nat.add_assoc,atJ] at e
  exact e

theorem classification (a : Agrees m 193) (g : Missing m) :
    ∃ (u : Fin 16 → Fin 16) (i : Fin 24), Function.Bijective u ∧
      u 6=0 ∧ rename u m (machine i) := by
  have h := observes a
  obtain ⟨v,b,bij,fit⟩ := classifyWord h g
  let u := v ∘ perm b
  have equiv : Function.Bijective u :=
    bij.comp (Function.Involutive.bijective (inverse b))
  have aligned : u 6=0 := by
    have y := fit 0 (by decide)
    rw [origin] at y
    simp only [put,dite_eq_right (by decide : ¬16+0<16),dite_eq_left (perm b 6).isLt] at y
    exact y.symm
  have foundSlot {s : Fin 16} {c : Bool} (r : act m (u s) c=none) :
      act (machine (index b)) s c=none := by
    cases e : act (machine (index b)) s c with
    | none => rfl
    | some t =>
      obtain ⟨w,d,j⟩ := t
      exact absurd (r.symm.trans (covers h fit e)) (by simp)
  obtain ⟨l,c,hole⟩ := g
  obtain ⟨s,rfl⟩ := equiv.2 l
  refine ⟨u,index b,equiv,aligned,?_⟩
  intro i z
  cases e : act (machine (index b)) i z with
  | none =>
    obtain ⟨rfl,rfl⟩ := uniqueSlot _ _ _ _ _ e (foundSlot hole)
    exact hole
  | some t =>
    obtain ⟨w,d,j⟩ := t
    exact covers h fit e

end TM17.Atlas
#print axioms TM17.Atlas.classification
