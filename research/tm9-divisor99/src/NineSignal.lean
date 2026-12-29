import NineFold
import NineTrial
/-! Nine states, a first state-word event, and the exact largest proper divisor. -/
set_option autoImplicit false
namespace TM16.Nine.Signal
open ZeroStart

abbrev code := Glory.code
abbrev raw := compressed code
abbrev reference := separate code 8
abbrev run9 := tick raw
abbrev run10 := tick reference

def merge (s : T) : S := if h : s.val < 9 then ⟨s.val,h⟩ else 6
def view (z : Zipper T) : Zipper S := ⟨merge z.state,z.back,z.fore⟩

theorem tableCheck :
    ∀ s : T, ∀ b : Bool, ∀ i : Instr T, reference s b = some i → raw (merge s) b = some (i.1,i.2.1,merge i.2.2) := by decide +kernel

theorem projection {a b : Zipper T} (h : run10 a = some b) :
    run9 (view a) = some (view b) := by
  have ht := tableCheck a.state (front a.fore)
  cases he : reference a.state (front a.fore) with
  | none => simp [run10,tick,he] at h
  | some i =>
    obtain ⟨w,d,s⟩ := i
    have hp := ht _ he
    have eq : swing a.back a.fore (w,d,s) = b := by simpa [run10,tick,he] using h
    subst b
    change (raw (merge a.state) (front a.fore)).map (swing a.back a.fore) = _
    rw [hp]
    cases d <;> rfl

theorem followPrefix {a b : Zipper T} {n : Nat} (h : iter run10 a n = some b) :
    iter run9 (view a) n = some (view b) := by
  induction n generalizing b with
  | zero => exact congrArg (Option.map view) h
  | succ n ih =>
    change (iter run10 a n).bind run10 = _ at h
    change (iter run9 (view a) n).bind run9 = _
    cases he : iter run10 a n with
    | none => rw [he] at h; contradiction
    | some z => rw [he] at h;rw [ih he];exact projection h

/-- The observer sees states A=0, K=6, G=3 only. -/
def signal (z : Zipper S) :=
  z.state = 0 ∧ (run9 z).map Zipper.state = some 6 ∧
    ((run9 z).bind run9).map Zipper.state = some 3

def fires (start : Zipper S) (t : Nat) :=
  ∃ z, iter run9 start t = some z ∧ signal z

def first (start : Zipper S) (t : Nat) :=
  fires start t ∧ ∀ k, k < t → ¬fires start k

theorem lastCell (z : Zipper T) :
    run10 z = none ↔ z.state = 6 ∧ front z.fore = true := by
  have a : ∀ s b, reference s b = none ↔ s=6 ∧ b=true := by decide +kernel
  simp only [run10,tick,Option.map_eq_none_iff,a]

theorem enter (z y : Zipper T) (h : run10 z = some y) (j : run10 y = none) :
    z.state = 0 := by
  have k : ∀ s b, (reference s b).map (fun i => i.2.2) = some 6 → s = 0 := by decide +kernel
  obtain ⟨u,hu⟩ := (lastCell y).mp j
  apply k _ (front z.fore)
  unfold run10 tick at h
  obtain ⟨a,ha,hb⟩ := Option.map_eq_some_iff.mp h
  rw [ha]
  rw [←hb] at u
  obtain ⟨w,d,s⟩ := a
  cases d <;> exact congrArg some u

theorem signal_iff (z : Zipper T) :
    signal (view z) ↔ ∃ y, run10 z = some y ∧ run10 y = none := by
  by_cases e : z.state = 0
  · obtain ⟨s,l,r⟩ := z
    change s = 0 at e
    subst s
    rcases r with _ | ⟨b,_ | ⟨d,t⟩⟩
    · simp [signal,view,run9,run10,tick,front,reference,raw,compressed,separate,table,code,Glory.code,full,labels,merge,swing]
    · cases b <;> simp [signal,view,run9,run10,tick,front,reference,raw,compressed,separate,table,code,Glory.code,full,labels,merge,swing]
    · cases b <;> cases d <;> simp [signal,view,run9,run10,tick,front,reference,raw,compressed,separate,table,code,Glory.code,full,labels,merge,swing]
  constructor
  · intro h
    have k : ∀ s, merge s = 0 → s = 0 := by decide +kernel
    exact False.elim (e (k _ h.1))
  · rintro ⟨y,a,b⟩
    exact False.elim (e (enter z y a b))

theorem first_of_last {a b : Zipper T} {t : Nat} (h : iter run10 a (t+1) = some b)
    (last : run10 b = none) : first (view a) t := by
  constructor
  · change (iter run10 a t).bind run10 = _ at h
    cases ht : iter run10 a t with
    | none => rw [ht] at h; contradiction
    | some z =>
      rw [ht] at h
      exact ⟨_,followPrefix ht,(signal_iff z).mpr ⟨b,h,last⟩⟩
  · rintro k lt ⟨x,hx,f⟩
    have sz : t+1 = k + (1+1+(t-k-1)) := by omega
    rw [sz,iter_add] at h
    cases hk : iter run10 a k with
    | none => rw [hk] at h; contradiction
    | some z =>
      rw [followPrefix hk] at hx
      cases Option.some.inj hx
      obtain ⟨y,hy,fail⟩ := (signal_iff z).mp f
      rw [hk] at h
      change iter run10 z (1+1+(t-k-1)) = _ at h
      have dead : iter run10 z (1+1) = none := by
        change (run10 z).bind run10 = _
        rw [hy]; exact fail
      rw [iter_add,dead] at h
      contradiction

def input (n : Nat) := trial labels code (n-2) 0 [] []
def output (s a : Nat) := atK labels code a 0 s [] []

theorem factor (n : Nat) (large : 2 ≤ n) :
    ∃ t s a, first (input n) t ∧ iter run9 (input n) (t+1) = some (output s a) ∧
      Hit n (a+1) ∧ s+a+1=n ∧ (n.Prime ↔ a = 0) := by
  obtain ⟨a,s,hit,sz,t,ht⟩ := fullTrial (delay10 code rfl) n (n-2) 0 [] [] (by omega) (by omega)
  cases t with
  | zero =>
    have e := congrArg Zipper.state (Option.some.inj ht)
    exact False.elim ((by decide : (1 : T) ≠ 6) e)
  | succ t =>
    refine ⟨t,s,a,first_of_last ht rfl,followPrefix ht,hit,sz,?_⟩
    rw [hit.prime]
    omega
end TM16.Nine.Signal
#print axioms TM16.Nine.Signal.factor
