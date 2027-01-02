import SwitchMachine
import SwitchBoot
/-! The two exits and the first time at which they can be recognized.
Recognition is local to the head, the adjacent cell, and the state. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace TM104.Switch
open ZeroStart S
variable {m : Mode} {n : ℕ}

def signal (y : Frame m) : Prop :=
  (y.1.val=15 ∨ y.1.val=2) ∧ y.2 0=false ∧ y.2 (-1)=false

def response (ok : Bool) := if ok then X else O

structure Exit (ok : Bool) (z : Zipper S) : Prop where
  tag : z.state=response ok
  lower : front z.back=false
  here : front z.fore=false
  value : z.fore.getD 2 false=(!ok)

theorem noStop {α : Type} {f : α → Option α} {x : α} (h : iter f x 2=some x)
    (t : ℕ) : ¬ Stops f x t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro hit
    obtain ⟨a,b⟩ := stop_split h hit
    exact ih (t-2) (by omega) b

theorem freeze (l r : Bits) :
    iter (tick prog) ⟨B,false::l,false::r⟩ 2=some ⟨B,false::l,false::r⟩ := rfl

theorem sourceQuiet {z : Zipper S} {t : ℕ} (hit : Stops (tick prog) z t)
    (pos : 0<t) (m : Mode) : ¬signal (view m z) := by
  obtain ⟨q,l,r⟩ := z
  rintro ⟨state,c,a⟩
  change idCode m q = 15 ∨ idCode m q = 2 at state
  have opts : q=B ∨ q=X ∨ q=O := by
    cases q <;> simp [idCode] at state ⊢
  change r.getD 0 false=false at c
  change l.getD 0 false=false at a
  have right : front r=false := by rw [front,List.headD_eq_getD];exact c
  rcases opts with rfl|rfl|rfl
  · have back : front l=false := by rw [front,List.headD_eq_getD];exact a
    have g : iter (tick prog) ⟨B,l,r⟩ 2=some ⟨B,false::l.tail,false::r.tail⟩ := by
      change (tick prog ⟨B,l,r⟩).bind (tick prog) = _
      have f : tick prog ⟨B,l,r⟩=some ⟨M,l.tail,false::false::r.tail⟩ := by
        simp only [tick,right,prog,Option.map_some,swing,back];rfl
      rw [f];rfl
    exact noStop (freeze _ _) _ (stop_split g hit).2
  · have a : Stops (tick prog) ⟨X,l,r⟩ 0 :=
      ⟨_,rfl,by simp [tick,right,prog]⟩
    have := (stop_split hit.choose_spec.1 a).1
    omega
  · have a : Stops (tick prog) ⟨O,l,r⟩ 0 :=
      ⟨_,rfl,by simp [tick,right,prog]⟩
    have := (stop_split hit.choose_spec.1 a).1
    omega

theorem exitStop {ok : Bool} {z : Zipper S} (h : Exit ok z) : tick prog z=none := by
  rw [tick,h.tag,h.here]
  cases ok <;> rfl

theorem visible {ok : Bool} {z : Zipper S} (h : Exit ok z) (m : Mode) :
    signal (view m z) ∧ (view m z).2 2=(!ok) := by
  refine ⟨⟨?_,?_,?_⟩,h.value⟩
  · change idCode m z.state=15 ∨ idCode m z.state=2
    rw [h.tag];cases ok <;> simp only [response,idCode] <;> split_ifs <;> simp
  · change z.fore.getD 0 false=false
    rw [←List.headD_eq_getD];exact h.here
  · change z.back.getD 0 false=false
    rw [←List.headD_eq_getD];exact h.lower

theorem silent {x z : Zipper S} {t : ℕ} {ok : Bool} (path : iter (tick prog) x t=some z)
    (h : Exit ok z) (m : Mode) (i : ℕ) (lt : i<t) :
    ∃ y, iter (step m) (view m x) i=some y ∧ ¬signal y := by
  have final : Stops (tick prog) x t := ⟨_,path,exitStop h⟩
  have p : ∃ y, iter (tick prog) x i=some y := by
    rw [show t=i+(t-i) by omega,iter_add] at path
    cases e : iter (tick prog) x i with
    | none => simp [e] at path
    | some a => exact ⟨_,rfl⟩
  obtain ⟨y,c⟩ := p
  exact ⟨_,project m c,sourceQuiet (stop_split c final).2 (by omega) m⟩
end TM104.Switch
#print axioms TM104.Switch.silent
