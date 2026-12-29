import PairInput
/-! Interpret the explicit 16-state binary machine on the two-sided tape.
The distinguished halt event is the first undefined transition. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace TM101.Row
open ZeroStart S

def number : S → Fin 16
  | N => 0 | A => 1 | B => 2 | D => 3 | E => 4 | F => 5 | G => 6 | H => 7
  | I => 8 | J => 9 | K => 10 | L => 11 | M => 12 | O => 13 | P => 14 | Q => 15
def name : Fin 16 → S
  | 0 => N | 1 => A | 2 => B | 3 => D | 4 => E | 5 => F | 6 => G | 7 => H
  | 8 => I | 9 => J | 10 => K | 11 => L | 12 => M | 13 => O | 14 => P | _ => Q
theorem named (s : S) : name (number s)=s := by cases s <;> rfl
theorem numbered : ∀ j, number (name j)=j := by decide +kernel

abbrev Frame := Fin 16 × (ℤ → Bool)
def view (x : Zipper S) : Frame := (number x.state,cells x.back x.fore)
def encoded (i : Instr S) : Instr (Fin 16) := (i.1,i.2.1,number i.2.2)
def machine (q : Fin 16) :=
  ((prog (name q) false).map encoded,(prog (name q) true).map encoded)
def step (x : Frame) : Option Frame :=
  let r := machine x.1
  (if x.2 0 then r.2 else r.1).map fun (w,d,q) =>
    let shift : Int := if d then 1 else -1
    (q, fun i =>
      let j := i + shift
      if j=0 then w else x.2 j)

theorem stepView (x : Zipper S) :
    step (view x) = (tick prog x).map view := by
  rcases x with ⟨s,l,r⟩
  have center : cells l r 0 = front r := List.headD_eq_getD.symm
  simp only [view, step, center, tick, machine, named]
  cases front r
  · cases prog s false <;> try rfl
    rename_i a
    rcases a with ⟨w,d,q⟩
    cases d
    · exact congrArg some (Prod.ext rfl (funext (fun i => (move_l l r w i).symm)))
    · exact congrArg some (Prod.ext rfl (funext (fun i => (move_r l r w i).symm)))
  · cases prog s true <;> try rfl
    rename_i a
    rcases a with ⟨w,d,q⟩
    cases d
    · exact congrArg some (Prod.ext rfl (funext (fun i => (move_l l r w i).symm)))
    · exact congrArg some (Prod.ext rfl (funext (fun i => (move_r l r w i).symm)))

abbrev go := tick prog
theorem iterObserve (x : Zipper S) (t : ℕ) :
    iter step (view x) t = (iter go x t).map view := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (iter step _ t).bind step=((iter go _ t).bind go).map view
    rw [ih]
    cases iter go x t with
    | none => rfl
    | some y => exact stepView y

theorem liftPath {x y : Zipper S} (p : ZeroStart.Path go x y) :
    ZeroStart.Path step (view x) (view y) := by
  obtain ⟨t,e⟩ := p
  exact ⟨t,by rw [iterObserve,e];rfl⟩


def Live (x : Frame) := x.1=0 ∧ ∀ i : ℤ, 0 ≤ i → x.2 i=false

theorem free {x : Frame} (h : Live x) : ∃ y, step x=some y ∧ Live y := by
  obtain ⟨e,a⟩ := h
  unfold step
  simp only [e,a 0 (by omega)]
  refine ⟨_,rfl,rfl,?_⟩
  intro i hi
  change (if i+1=0 then true else x.2 (i+1))=false
  split
  · omega
  exact a _ (by omega)

theorem forever {x : Frame} (h : Live x) (t : ℕ) : ¬ Stops step x t := by
  induction t generalizing x with
  | zero =>
    rintro ⟨b,c,z⟩
    have eq : x=b := Option.some.inj c
    obtain ⟨y,a,_⟩ := free h
    rw [← eq,a] at z
    contradiction
  | succ t ih =>
    obtain ⟨y,a,b⟩ := free h
    have st : iter step x 1=some y := a
    exact fun f => ih b (stop_split st f).2

theorem green (l : Bits) : Live (view ⟨N,l,[false,false]⟩) := by
  refine ⟨rfl,?_⟩
  rintro (_|k) hi
  · rename_i n
    cases n with
    | zero => rfl
    | succ n => cases n <;> rfl
  · omega

theorem classify {n : ℕ} {x : Zipper S} (h : Outcome n [] [] x) :
    (∃ t, Stops step (view x) t) ↔ ¬ HasPair n := by
  rcases h with ⟨no,st⟩|⟨p,q,a,b,e,_,_,hd⟩
  · obtain ⟨t,u⟩ := liftPath st
    exact ⟨fun _ => no,fun _ => ⟨t,_,u,rfl⟩⟩
  obtain ⟨t,u⟩ := liftPath hd
  have live : Live (view (printPair p q [] (pad false 2 []))) := green _
  constructor
  · rintro ⟨v,y⟩
    exact False.elim (forever live _ (stop_split u y).2)
  exact fun no => False.elim (no ⟨p,q,a,b,e⟩)
end TM101.Row
#print axioms TM101.Row.classify
