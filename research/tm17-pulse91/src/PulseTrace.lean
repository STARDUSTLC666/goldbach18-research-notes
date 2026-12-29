import SparkSignal
import Mathlib.Data.Fintype.Card
/-! Exact cost of keeping a prefix of the redirected trajectory.
The synchronous distinguishability test follows the observation in
cyanseek's comment on discussion #15484 (discussioncomment-20860282).
The trace, witness, upper construction and formalization here are new. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
namespace TM17.PulseTrace
open Pulse (trajectory control)

variable {k n : ℕ} {m : Machine k} {s : Fin k}

def ink (M : Machine k) (c : Option (Config k)) : Option (Bool × Bool) :=
  c.bind fun y => (act M y.1 (y.2 0)).map fun e => (e.1,e.2.1)

def paint (i : ℕ) := ink (control i) (trajectory i)
def sample (i : ℕ) : Bool :=
  ((trajectory i).getD (blank 0)).2 0

/-- Only the written bit and head direction are compared. -/
def Matches (M : Machine k) (start : Fin k) (N : ℕ) : Prop :=
  ∀ i : Fin N, ink M (run M (blank start) i.val) = paint i.val

instance (M : Machine k) (start : Fin k) (N : ℕ) : Decidable (Matches M start N) := by
  unfold Matches
  infer_instance

theorem reference (i : ℕ) : ∃ v, paint i=some v := by
  obtain ⟨c,h,l⟩ := Pulse.live i
  unfold paint
  rw [h]
  cases e : act (control i) c.1 (c.2 0) with
  | none =>
    unfold act at e
    simp [step,e] at l
  | some a =>
    refine ⟨(a.1,a.2.1),?_⟩
    simp [ink,e]

theorem align (h : Matches m s n) {t : ℕ} (ht : t≤n) :
    ∃ a b, run m (blank s) t=some a ∧ trajectory t=some b ∧ a.2=b.2 := by
  induction t with
  | zero => exact ⟨blank s,blank 0,rfl,rfl,rfl⟩
  | succ t ih =>
    obtain ⟨a,b,ha,hb,same⟩ := ih (by omega)
    obtain ⟨v,pv⟩ := reference t
    have g : ink m (run m (blank s) t)=some v := (h ⟨t,by omega⟩).trans pv
    unfold paint at pv
    rw [ha] at g
    rw [hb] at pv
    change (act m a.1 (a.2 0)).map (fun e => (e.1,e.2.1))=some v at g
    change (act (control t) b.1 (b.2 0)).map (fun e => (e.1,e.2.1))=some v at pv
    obtain ⟨⟨w,d,u⟩,hm,rfl⟩ := Option.map_eq_some_iff.mp g
    obtain ⟨⟨z,f,l⟩,hp,eq⟩ := Option.map_eq_some_iff.mp pv
    change (z,f)=(w,d) at eq
    cases eq
    change ∃ a' b', (run m (blank s) t).bind (step m)=some a' ∧
      trajectory (t+1)=some b' ∧ a'.2=b'.2
    rw [ha,Pulse.transition,hb,Option.bind_some,Option.bind_some]
    unfold act at hm hp
    simp only [step,hm,hp,Option.map_some]
    simp [same]

def state (M : Machine k) (start : Fin k) (i : ℕ) :=
  ((run M (blank start) i).getD (blank start)).1

theorem move (h : Matches m s n) {t : ℕ} (ht : t<n) :
    ∃ w d, paint t=some (w,d) ∧
    act m (state m s t) (sample t)=some (w,d,state m s (t+1)) := by
  obtain ⟨a,b,ha,hb,e⟩ := align h (show t≤n by omega)
  obtain ⟨⟨w,d⟩,hp⟩ := reference t
  have g : ink m (run m (blank s) t)=some (w,d) := (h ⟨t,ht⟩).trans hp
  rw [ha] at g
  change (act m a.1 (a.2 0)).map (fun e => (e.1,e.2.1))=some (w,d) at g
  obtain ⟨⟨z,f,q⟩,m1,m2⟩ := Option.map_eq_some_iff.mp g
  change (z,f)=(w,d) at m2
  cases m2
  have st : state m s (t+1)=q := by
    change (((run m (blank s) t).bind (step m)).getD (blank s)).1=q
    unfold act at m1
    rw [ha,Option.bind_some]
    simp only [step,m1,Option.map_some,Option.getD_some]
  refine ⟨_,_,hp,?_⟩
  rw [st]
  unfold state sample
  rw [ha,hb,Option.getD_some,Option.getD_some,←e]
  exact m1


theorem forced (h : Matches m s n) {i j : ℕ} (a : i<n) (b : j<n)
    (read : sample i=sample j) (st : state m s i=state m s j) :
    paint i=paint j ∧ state m s (i+1)=state m s (j+1) := by
  obtain ⟨w,d,x,y⟩ := move h a
  obtain ⟨v,f,u,r⟩ := move h b
  rw [st,read,r] at y
  simp only [Option.some.injEq,Prod.mk.injEq] at y
  exact ⟨by rw [x,u,y.1,y.2.1],y.2.2.symm⟩

def incompatible (N : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,_,_ => false
  | d+1,i,j => decide (i<N ∧ j<N) && (sample i == sample j) &&
      (!(paint i == paint j) || incompatible N d (i+1) (j+1))

theorem distinct (h : Matches m s n) {d i j : ℕ}
    (e : incompatible n d i j=true) : state m s i≠state m s j := by
  induction d generalizing i j with
  | zero => contradiction
  | succ d ih =>
    simp only [incompatible,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at e
    obtain ⟨⟨⟨a,b⟩,read⟩,e⟩ := e
    intro eq
    obtain ⟨inkEq,st⟩ := forced h a b read eq
    rw [inkEq] at e
    simp only [beq_self_eq_true,Bool.not_true,Bool.false_or] at e
    exact ih e st

def positions (i : Fin 18) : ℕ :=
  match i.val with
  | 11 => 11 | 12 => 26 | 13 => 12 | 14 => 41
  | 15 => 25 | 16 => 40 | 17 => 42 | t => t

theorem cluster : ∀ i j : Fin 18, i≠j →
    incompatible 44 12 (positions i) (positions j)=true := by decide +kernel

theorem eighteen (h : Matches m s 44) : 18≤k := by
  let f (i : Fin 18) := state m s (positions i)
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    exact distinct h (cluster i j ne) eq
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f inj

/-- States 0 through 10 count the initial writes. -/
def short : Machine 17
  | 0 => (some (true,true,1),some (true,true,1))
  | 1 => (some (true,true,2),some (true,false,2))
  | 2 => (some (true,true,3),some (true,true,15))
  | 3 => (some (true,true,4),none)
  | 4 => (some (true,true,5),none)
  | 5 => (some (true,true,6),none)
  | 6 => (some (true,true,7),none)
  | 7 => (some (true,true,8),none)
  | 8 => (some (true,true,9),none)
  | 9 => (some (true,true,10),none)
  | 10 => (some (true,true,11),none)
  | 11 => (some (false,true,12),none)
  | 12 => (some (true,false,12),some (false,false,13))
  | 13 => (some (false,false,14),some (true,false,13))
  | 14 => (some (false,true,14),some (true,true,0))
  | 15 => (some (false,false,16),some (false,true,15))
  | _ => (some (true,false,13),none)

theorem fortyThree : Matches short 0 43 := by decide +kernel

theorem bound (small : k≤17) (h : Matches m s n) : n≤43 := by
  by_contra! big
  have sub : Matches m s 44 := fun i => h ⟨i.val,by omega⟩
  have := eighteen sub
  omega

theorem exactPrefix :
    (∃ M : Machine 17, Matches M 0 43 ∧ ∃ a b, act M a b=none) ∧
    ∀ (k : ℕ) (M : Machine k) (s : Fin k) (n : ℕ), k≤17 → Matches M s n → n≤43 :=
  ⟨⟨short,fortyThree,3,true,rfl⟩,fun _ _ _ _ => bound⟩

end TM17.PulseTrace
#print axioms TM17.PulseTrace.align
#print axioms TM17.PulseTrace.eighteen
#print axioms TM17.PulseTrace.exactPrefix
