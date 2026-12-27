import TimeWord
import TickTrial
/-! Following the exact path to the first O, using the earlier masked
transition. No inference is made from an unspecified later visit. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace New18.Room.Time32
open Orbit31
variable {x y v : Conf} {s t : State} {a b : Bool}

def Path (x y : Conf) := ∃ n, Track x y n
def Land (x y : Conf) := Path x y ∧ y.s=.O

lemma seq (g : Path x y) (h : Path y v) : Path x v := by
  obtain ⟨_,e⟩ := g
  obtain ⟨_,d⟩ := h
  exact ⟨_,e.next d⟩

lemma right (h : action s a=(b,true,t)) (l r : Tape) (ne : s≠.O := by decide) :
    Path (R s l (a::r)) (R t (b::l) r) := ⟨_,rt ne h l r⟩
lemma left (h : action s a=(b,false,t)) (l r : Tape) (ne : s≠.O := by decide) :
    Path (L s (a::l) r) (L t l (b::r)) := ⟨_,New18.lt ne h l r⟩
lemma west (s : State) (h : action s true=(true,false,s)) (n : ℕ) (l r : Tape)
    (ne : s≠.O := by decide) :
    Path (L s (w n ++ l) r) (L s l (w n ++ r)) := ⟨_,ls ne h n l r⟩
lemma east (s : State) (h : action s true=(true,true,s)) (n : ℕ) (l r : Tape)
    (ne : s≠.O := by decide) :
    Path (R s l (w n ++ r)) (R s (w n ++ l) r) := ⟨_,rs ne h n l r⟩

lemma frozen (g : x.s=.O) (i : ℕ) : run mask x i=x := by
  induction i with
  | zero => rfl
  | succ i ih => rw [run,ih,mask,ite_eq_left g]

lemma Land.pass (g : Land x y) (a : Path x v) : Land v y := by
  obtain ⟨⟨n,h⟩,e⟩ := g
  obtain ⟨i,k⟩ := a
  refine ⟨⟨n,?_⟩,e⟩
  unfold Track at *
  rw [←k,←run_add,add_comm,run_add,h,frozen e]

lemma Land.eq (g : Land x y) (a : Path x v) (e : v.s=.O) : y=v := by
  obtain ⟨n,h⟩ := (g.pass a).1
  exact h.symm.trans (frozen e _)

lemma Land.exclude (g : Land x y) (P : Conf → Prop) (a : P x)
    (keep : ∀ z, P z → P (step z)) (no : ∀ z, P z → z.s≠.O) : False := by
  have hold (i : ℕ) : P (run mask x i) := by
    induction i with
    | zero => exact a
    | succ i ih => rw [run,mask,ite_eq_right (no _ ih)];exact keep _ ih
  obtain ⟨⟨i,h⟩,e⟩ := g
  exact no _ (hold i) (h.symm ▸ e)

lemma Land.unwind (g : Land x y) (h : x.s≠.O) : Land (step x) y :=
  g.pass ⟨1,show mask x=step x by rw [mask,ite_eq_right h]⟩

end New18.Room.Time32
#print axioms New18.Room.Time32.Land.pass
