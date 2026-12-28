import BeaconCore
import Mathlib.Data.Fintype.Fin
/-! Adapted from STARDUSTLC666's R79 Relay17 boundary proofs,
Apache-2.0. The control rows in the safe left subsystem are shared. -/
/-! Left-escape invariant for Beacon17. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace TM17.Beacon.Boundary

def HaltAt (x : Config 17) (t : ℕ) : Prop := ∃ y, run machine x t=some y ∧ step machine y=none
def Halts (x : Config 17) := ∃ t, HaltAt x t
def Live (x : Config 17) := ∀ t, run machine x t ≠ none

variable {t : ℕ}

theorem haltDead {c : Config 17} (h : HaltAt c t) : run machine c (t+1)=none := by
  obtain ⟨z,g,dead⟩ := h
  change (run machine c t).bind _=none
  rw [g,Option.bind_some,dead]

theorem deadHalts {c : Config 17} (h : run machine c t=none) : Halts c := by
  induction t with
  | zero => contradiction
  | succ t ih =>
    change (run machine c t).bind _=none at h
    cases eq : run machine c t with
    | none => exact ih eq
    | some y =>
      rw [eq,Option.bind_some] at h
      exact ⟨t,y,eq,h⟩

theorem notHalt {c : Config 17} (h : Live c) : ¬Halts c := by
  rintro ⟨m,g⟩
  exact h _ (haltDead g)

def advanceView (x : Config 17) (a : Move 17) : Config 17 :=
  (a.2.2, fun i =>
    let j := i + (if a.2.1 then (1 : ℤ) else -1)
    if j=0 then a.1 else x.2 j)

theorem stepView (x : Config 17) :
    step machine x=(act machine x.1 (x.2 0)).map (advanceView x) := rfl


abbrev Belt := ℤ → Bool
abbrev State := Fin 17

def left (x : Belt) (b : Bool) : Belt :=
  fun i => if i + -1 = 0 then b else x (i + -1)

def right (x : Belt) (b : Bool) : Belt :=
  fun i => if i + 1 = 0 then b else x (i + 1)

variable {x : Belt} {b w : Bool} {s q : State} {c : Config 17}

theorem toLeft (h : x 0=b) (a : act machine s b=some (w,false,q)) :
    step machine (s,x)=some (q,left x w) := by
  rw [stepView]
  change (act machine s (x 0)).map _=_
  rw [h,a]
  rfl

theorem toRight (h : x 0=b) (a : act machine s b=some (w,true,q)) :
    step machine (s,x)=some (q,right x w) := by
  rw [stepView]
  change (act machine s (x 0)).map _=_
  rw [h,a]
  rfl

theorem closedLive {P : Config 17 → Prop}
    (closed : ∀ {z}, P z → ∃ y, step machine z=some y ∧ P y)
    (h : P c) : Live c := by
  intro t
  induction t generalizing c with
  | zero => intro bad;contradiction
  | succ t ih =>
    obtain ⟨y,g,safe⟩ := closed h
    rw [Nat.add_comm,run_add]
    change (step machine c).bind _ ≠ none
    rw [g,Option.bind_some]
    exact ih safe

def Z (x : Belt) (k : ℤ) := ∀ i, i≤k → x i=false
def T (x : Belt) (k : ℤ) := ∀ i j, i≤j → j≤k → x i=true → x j=true
def U (x : Belt) (k : ℤ) := ∀ i j l, i≤j → j≤l → l≤k → x i=true → x l=true → x j=true

theorem leftBit (x : Belt) (b : Bool) {i : ℤ} (hi : i≤0) : left x b i=x (i + -1) :=
  ite_eq_right (by omega)

theorem leftT (h : T x 0) (b : Bool) : T (left x b) 0 := by
  intro i j ij hi f
  rw [leftBit _ _ hi]
  rw [leftBit _ _ (by omega)] at f
  exact h _ _ (by omega) (by omega) f

theorem leftU {k : ℤ} (h : U x k) (hk : -1≤k) (b : Bool) : U (left x b) 0 := by
  intro i j l ij jl hi f g
  rw [leftBit _ _ (by omega)]
  rw [leftBit _ _ (by omega)] at f g
  exact h _ _ _ (by omega) (by omega) (by omega) f g

theorem extendT (h : T x (-1)) (b : Bool) (ok : b=true ∨ Z x (-1)) :
    T (right x b) (-1) := by
  intro i j ij hi f
  by_cases endHere : j=(-1)
  · subst j
    rcases ok with rfl|all
    · rfl
    by_cases same : i=(-1)
    · exact same ▸ f
    simp only [right, ite_eq_right (show i+1≠0 by omega),all (i+1) (by omega)] at f
    contradiction
  rw [right,ite_eq_right (show j+1≠0 by omega)]
  rw [right,ite_eq_right (show i+1≠0 by omega)] at f
  exact h _ _ (by omega) (by omega) f

theorem extendU (h : U x (-1)) (ok : b=false ∨ (U x 0 ∧ x 0=true)) : U (right x b) (-1) := by
  intro i j l ij jl hi f g
  by_cases last : l=(-1)
  · subst l
    rcases ok with rfl|⟨h0,z⟩
    · contradiction
    by_cases same : j=(-1)
    · exact same.symm ▸ g
    rw [right,ite_eq_right (show j+1≠0 by omega)]
    rw [right,ite_eq_right (show i+1≠0 by omega)] at f
    exact h0 _ _ 0 (by omega) (by omega) (by decide) f z
  rw [right,ite_eq_right (show j+1≠0 by omega)]
  rw [right,ite_eq_right (show i+1≠0 by omega)] at f
  rw [right,ite_eq_right (show l+1≠0 by omega)] at g
  exact h _ _ _ (by omega) (by omega) (by omega) f g

inductive Safe : Config 17 → Prop
  | h (x : Belt) (u : T x 0) : Safe (7,x)
  | i (x : Belt) (u : Z x 0) : Safe (8,x)
  | l (x : Belt) (u : T x (-1)) : Safe (11,x)
  | f (x : Belt) (u : U x (-1)) : Safe (5,x)
  | m (x : Belt) (u : U x 0) (e : x 0=false ∨ x 1=false) : Safe (12,x)
  | g (x : Belt) (u : U x 0) : Safe (6,x)
  | b (x : Belt) (u : U x (-1)) (e : x 0=false ∨ x (-1)=false) : Safe (1,x)

theorem safeStep (h : Safe c) : ∃ y, step machine c=some y ∧ Safe y := by
  cases h with
  | h x u =>
    cases e : x 0 with
    | false =>
      refine ⟨_,toLeft e rfl,Safe.i _ ?_⟩
      intro j hj
      rw [leftBit x _ hj]
      apply Bool.eq_false_iff.mpr
      intro bit
      have z := u _ 0 (by omega) (by decide) bit
      rw [e] at z
      contradiction
    | true => exact ⟨_,toLeft e rfl,Safe.h _ (leftT u true)⟩
  | i x u =>
    exact ⟨_,toRight (u 0 (by decide)) rfl,Safe.l _
      (extendT (fun a _ le bound f => by rw [u a (by omega)] at f;contradiction)
        false (Or.inr (fun j hj => u j (by omega))))⟩
  | l x u =>
    have next := extendT u true (Or.inl rfl)
    cases e : x 0 with
    | false => exact ⟨_,toRight e rfl,Safe.f _
        (fun i j _ ij jl hi bit _ => next i j ij (by omega) bit)⟩
    | true => exact ⟨_,toRight e rfl,Safe.l _ next⟩
  | f x u =>
    cases e : x 0 with
    | false => exact ⟨_,toLeft e rfl,Safe.m _ (leftU u (by decide) _) (Or.inr rfl)⟩
    | true => exact ⟨_,toRight e rfl,Safe.f _ (extendU u (Or.inl rfl))⟩
  | m x u guard =>
    cases e : x 0 with
    | false => exact ⟨_,toLeft e rfl,Safe.g _ (leftU u (by decide) _)⟩
    | true =>
      have off : x 1=false := guard.resolve_left (by rw [e];decide)
      have prior : U x (-1) := fun i j l ij jl hi => u i j l ij jl (by omega)
      exact ⟨_,toRight e rfl,Safe.b _ (extendU prior (Or.inr ⟨u,e⟩)) (Or.inl off)⟩
  | g x u =>
    cases e : x 0 with
    | false => exact ⟨_,toLeft e rfl,Safe.g _ (leftU u (by decide) _)⟩
    | true =>
      refine ⟨_,toLeft e rfl,Safe.h _ ?_⟩
      intro i j ij hi f
      rw [leftBit _ _ hi]
      rw [leftBit _ _ (by omega)] at f
      exact u _ _ 0 (by omega) (by omega) (by decide) f e
  | b x u guard =>
    cases e : x 0 with
    | false => exact ⟨_,toRight e rfl,Safe.b _ (extendU u (Or.inl rfl)) (Or.inr rfl)⟩
    | true =>
      have off : x (-1)=false := guard.resolve_left (by rw [e];decide)
      exact ⟨_,toLeft e rfl,Safe.m _ (leftU u (by decide) _) (Or.inl off)⟩

theorem safeLive (h : Safe c) : Live c := closedLive safeStep h

end TM17.Beacon.Boundary
#print axioms TM17.Beacon.Boundary.safeLive
