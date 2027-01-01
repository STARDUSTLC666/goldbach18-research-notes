import StreamCore
/-! Quick16 (NidoSen) on a two-way blank tape.
    A path is compressed in blocks of one or three reference steps.
    No signal can occur inside such a block. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace QuickStream
open ZeroStart ZeroStart.Glory ZeroStart.Ascent ZeroStart.Ascent.S

abbrev X := Fin 16 × (Int → Bool)
abbrev Act := Instr (Fin 16)

def table (i : Fin 16) (b : Bool) : Act :=
  match i.val with
  | 0 => if b then (true, false, 6) else (true, false, 5)
  | 1 => if b then (true, true, 1) else (false, true, 10)
  | 2 => if b then (true, true, 2) else (false, false, 0)
  | 3 => if b then (true, false, 14) else (false, true, 2)
  | 4 => if b then (false, true, 14) else (false, false, 9)
  | 5 => if b then (true, false, 12) else (true, true, 5)
  | 6 => if b then (false, false, 6) else (false, false, 7)
  | 7 => if b then (true, false, 7) else (true, false, 8)
  | 8 => if b then (false, true, 11) else (false, true, 1)
  | 9 => if b then (false, true, 14) else (false, true, 9)
  | 10 => if b then (false, true, 3) else (false, true, 13)
  | 11 => if b then (true, true, 11) else (false, true, 5)
  | 12 => if b then (true, false, 6) else (false, true, 2)
  | 13 => if b then (true, true, 2) else (true, true, 13)
  | 14 => if b then (true, true, 14) else (true, false, 15)
  | _ => if b then (false, false, 12) else (false, false, 4)

def go (x : X) : X :=
  let a := table x.1 (x.2 0)
  (a.2.2,fun i =>
    let j := i + (if a.2.1 then 1 else -1)
    if j=0 then a.1 else x.2 j)

def run (x : X) (d : Nat) : X := (go^[d]) x
theorem runAdd (x : X) (d e : Nat) : run x (d+e) = run (run x d) e := by
  rw [Nat.add_comm]
  exact Function.iterate_add_apply go e d x

def alarm (x : X) := x.1=12 ∧ x.2 0=false ∧ x.2 1=false
def enc : S → Fin 16
  | A => 1 | B => 2 | C => 0 | D => 3 | E => 4 | F => 5 | G => 6
  | H => 7 | I => 8 | J => 9 | K => 10 | L => 11 | M => 12
  | N => 13 | O => 12 | P => 14 | Q => 15

def pic (z : Z) : X := (enc z.state,cells z.back z.fore)
def safe (z : Z) : Prop :=
  (z.state=M → z.fore.tail.head? = some true) ∧
  (z.state=O → z.fore.tail.head? = some false)

theorem regular (s : S) (b : Bool) (hne : s ≠ O) :
    ∃ a, prog s b = some a ∧ table (enc s) b = (a.1,a.2.1,enc a.2.2) ∧
      (a.2.2=M → a.2.1=false ∧ a.1=true) ∧
      (a.2.2=O → a.2.1=false ∧ a.1=false) := by
  cases s <;> cases b <;> first
    | contradiction
    | exact ⟨_,rfl,rfl,by decide,by decide⟩

theorem move (s : S) (l r : Bits) (a : Instr S)
    (h : table (enc s) (front r) = (a.1,a.2.1,enc a.2.2)) :
    go (pic ⟨s,l,r⟩) = pic (swing l r a) := by
  have c : cells l r 0 = front r := List.headD_eq_getD.symm
  rcases a with ⟨w,d,q⟩
  simp only [go,pic,c,h]
  cases d
  · exact Prod.ext rfl (funext (fun i => (move_l l r w i).symm))
  · exact Prod.ext rfl (funext (fun i => (move_r l r w i).symm))

theorem notAlarm (s : S) (l r : Bits) (hne : s ≠ O) (h : safe ⟨s,l,r⟩) :
    ¬ alarm (pic ⟨s,l,r⟩) := by
  rintro ⟨e,_,u⟩
  have sm : s=M := by
    change enc s=12 at e
    cases s <;> first | rfl | contradiction
  have h1 : r.tail.head?=some true := h.1 sm
  match r with
  | [] => contradiction
  | [_] => contradiction
  | _::b::_ =>
    have eq : b=true := Option.some.inj h1
    change b=false at u
    simp_all

def Quiet (x y : X) (d : Nat) :=
  run x d=y ∧ ∀ i, i<d → ¬ alarm (run x i)

theorem quietPrepend {x y z : X} {d : Nat} (m : go x=y) (no : ¬ alarm x)
    (q : Quiet y z d) : Quiet x z (d+1) := by
  subst y
  refine ⟨q.1,?_⟩
  rintro (_|i) h
  · exact no
  exact q.2 i (by omega)

def cutState (z : Z) := z.state ≠ B ∧ z.state ≠ C
theorem compressed (t : Nat) (x y : Z) (sx : safe x)
    (cy : cutState y) (h : iter old x t = some y) :
    ∃ d, Quiet (pic x) (pic y) d ∧ (0<t → 0<d) := by
  induction t using Nat.strongRecOn generalizing x with
  | ind t ih =>
    cases t with
    | zero =>
      have e : x=y := Option.some.inj h
      subst y
      exact ⟨0,⟨rfl,by simp⟩,id⟩
    | succ t =>
      rcases x with ⟨s,l,r⟩
      by_cases os : s=O
      · subst s
        have sh : r.tail.head? = some false := sx.2 rfl
        obtain ⟨b,v,eq⟩ : ∃ b v, r=b::false::v := by
          match r with
          | [] => contradiction
          | [_] => contradiction
          | a::c::u => exact ⟨a,u,by rw [show c=false from Option.some.inj sh]⟩
        subst r
        cases b
        · rw [Nat.add_comm,iter_add] at h
          contradiction
        match t with
        | 0 =>
          have hy := Option.some.inj h
          subst y
          exact False.elim (cy.1 rfl)
        | 1 =>
          have hy := Option.some.inj h
          subst y
          exact False.elim (cy.2 rfl)
        | t+2 =>
          let z := Lpos G l (true::false::v)
          have first : iter old ⟨O,l,true::false::v⟩ 3=some z := rfl
          rw [show t+2+1 = 3+t by omega,iter_add,first] at h
          obtain ⟨d,q,_⟩ := ih t (by omega) z (by constructor <;> intro h0 <;>
            change G=_ at h0 <;> contradiction) h
          have m : go (pic ⟨O,l,true::false::v⟩) = pic z :=
            move O l (true::false::v) (true,false,G) rfl
          exact ⟨d+1,quietPrepend m (fun a => by cases a.2.1) q,fun _ => by omega⟩
      obtain ⟨a,pa,qa,am,ao⟩ := regular s (front r) os
      have first : iter old ⟨s,l,r⟩ 1=some (swing l r a) := by
        change (prog s (front r)).map _ = _
        rw [pa]
        rfl
      rw [Nat.add_comm,iter_add,first] at h
      have sa : safe (swing l r a) := by
        rcases a with ⟨w,d,q⟩
        cases d
        · exact ⟨fun e => congrArg some (am e).2,fun e => congrArg some (ao e).2⟩
        exact ⟨fun e => absurd (am e).1 (show ¬ true=false by decide),fun e => absurd (ao e).1 (show ¬ true=false by decide)⟩
      obtain ⟨d,q,_⟩ := ih t (by omega) _ sa h
      exact ⟨d+1,quietPrepend (move s l r a qa) (notAlarm s l r os sx) q,fun _ => by omega⟩
end QuickStream
#print axioms QuickStream.compressed
