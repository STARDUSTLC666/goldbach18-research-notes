import StreamResult
/-! Deleting one or more actions cannot turn Quick16 into a solution of
    the blank search task. Count *defined* transitions prior to a halt. -/
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace QuickStream.Deletion
open ZeroStart

abbrev Program16 := Fin 16 → Option Act × Option Act
def read (p : Program16) (q : Fin 16) (b : Bool) :=
  if b then (p q).2 else (p q).1
def step (p : Program16) (x : X) : Option X :=
  (read p x.1 (x.2 0)).map fun (w,r,q) =>
    let d : Int := if r then 1 else -1
    (q,fun i => let j := i+d; if j=0 then w else x.2 j)
def subtable (p : Program16) :=
  (∀ q b, read p q b=none ∨ read p q b=some (table q b)) ∧
  (∃ q b, read p q b=none)

def used (q : Fin 16) (b : Bool) :=
  ∃ t, t ≤ 185 ∧ (trace t).1=q ∧ (trace t).2 0=b

theorem jump {t d : Nat} {x y : QZ} (startAt : trace t=frame x)
    (h : timer d x=y) : trace (t+d)=frame y := by
  unfold trace at *
  rw [runAdd,startAt,timerFrame,h]

theorem seen {t : Nat} {x : QZ} (e : trace t=frame x) (d : Nat)
    (h : t+d ≤ 185) : used (timer d x).state (front (timer d x).fore) := by
  refine ⟨t+d,h,?_⟩
  rw [jump (d:=d) e rfl]
  exact ⟨rfl,List.headD_eq_getD.symm⟩
def z182 : QZ := ⟨1,[false,false],[true,false,false,false,false,false,true,false,true]⟩

set_option maxRecDepth 4096 in
theorem coverage (q : Fin 16) (b : Bool) : used q b := by
  have e0 : trace 0=frame z0 := by
    change start=frame z0
    refine Prod.ext rfl ?_
    funext i
    cases i <;> simp [frame,z0,cells,start]
  have e7 : trace 7=frame z7 := jump (d:=7) e0 rfl
  have e14 : trace 14=frame z14 := jump (d:=7) e7 rfl
  have e21 : trace 21=frame z21 := jump (d:=7) e14 rfl
  have e28 : trace 28=frame z28 := jump (d:=7) e21 rfl
  have e35 : trace 35=frame z35 := jump (d:=7) e28 rfl
  have e42 : trace 42=frame z42 := jump (d:=7) e35 rfl
  have e49 : trace 49=frame z49 := jump (d:=7) e42 rfl
  have e56 : trace 56=frame z56 := jump (d:=7) e49 rfl
  have e63 : trace 63=frame z63 := jump (d:=7) e56 rfl
  have e70 : trace 70=frame z70 := jump (d:=7) e63 rfl
  have e77 : trace 77=frame z77 := jump (d:=7) e70 rfl
  have e84 : trace 84=frame z84 := jump (d:=7) e77 rfl
  have e91 : trace 91=frame z91 := jump (d:=7) e84 rfl
  have e98 : trace 98=frame z98 := jump (d:=7) e91 rfl
  have e105 : trace 105=frame z105 := jump (d:=7) e98 rfl
  have e112 : trace 112=frame z112 := jump (d:=7) e105 rfl
  have e119 : trace 119=frame z119 := jump (d:=7) e112 rfl
  have e126 : trace 126=frame z126 := jump (d:=7) e119 rfl
  have e133 : trace 133=frame z133 := jump (d:=7) e126 rfl
  have e140 : trace 140=frame z140 := jump (d:=7) e133 rfl
  have e147 : trace 147=frame z147 := jump (d:=7) e140 rfl
  have e154 : trace 154=frame z154 := jump (d:=7) e147 rfl
  have e161 : trace 161=frame z161 := jump (d:=7) e154 rfl
  have e168 : trace 168=frame z168 := jump (d:=7) e161 rfl
  have e175 : trace 175=frame z175 := jump (d:=7) e168 rfl
  have e182 : trace 182=frame z182 := jump (d:=7) e175 rfl
  fin_cases q <;> cases b
  · exact seen e0 0 (by decide)
  · exact seen e35 0 (by decide)
  · exact seen e7 1 (by decide)
  · exact seen e7 0 (by decide)
  · exact seen e28 6 (by decide)
  · exact seen e28 5 (by decide)
  · exact seen e28 4 (by decide)
  · exact seen e7 3 (by decide)
  · exact seen e14 2 (by decide)
  · exact seen e7 6 (by decide)
  · exact seen e0 1 (by decide)
  · exact seen e0 2 (by decide)
  · exact seen e0 4 (by decide)
  · exact seen e56 5 (by decide)
  · exact seen e0 5 (by decide)
  · exact seen e49 0 (by decide)
  · exact seen e0 6 (by decide)
  · exact seen e49 2 (by decide)
  · exact seen e14 3 (by decide)
  · exact seen e14 6 (by decide)
  · exact seen e70 1 (by decide)
  · exact seen e7 2 (by decide)
  · exact seen e49 5 (by decide)
  · exact seen e49 3 (by decide)
  · exact seen e56 0 (by decide)
  · exact seen e0 3 (by decide)
  · exact seen e182 3 (by decide)
  · exact seen e70 2 (by decide)
  · exact seen e7 4 (by decide)
  · exact seen e21 0 (by decide)
  · exact seen e7 5 (by decide)
  · exact seen e21 3 (by decide)

/- A finite certificate for all even numbers from 4 through 374 inclusive. -/
def small (k : Nat) : Nat :=
  ([
    2,3,3,3,5,3,3,5,3,3,5,3,5,7,3,3,5,7,3,5,3,3,5,3,5,
    7,3,5,7,3,3,5,7,3,5,3,3,5,7,3,5,3,5,7,3,5,7,19,3,5,
    3,3,5,3,3,5,3,5,7,13,11,13,19,3,5,3,5,7,3,3,5,7,11,11,3,
    3,5,7,3,5,7,3,5,3,5,7,3,5,7,3,3,5,7,11,11,3,3,5,3,3,
    5,7,11,11,13,3,5,7,23,11,13,3,5,3,3,5,3,5,7,3,3,5,7,11,11,
    3,5,7,3,5,7,3,5,7,3,3,5,7,3,5,3,3,5,7,11,11,3,5,7,19,
    11,13,31,3,5,3,3,5,3,5,7,13,11,13,19,3,5,7,3,5,7,29,11,3,3,
    5,3,5,7,3,5,7,19,3,5,7
  ] : List Nat).getD k 0

set_option maxRecDepth 8192 in
theorem certificate : ∀ k : Fin 186, (small k).Prime ∧
    (4+2*k.val-small k).Prime ∧ small k ≤ 4+2*k.val := by decide +kernel

theorem lower {n : Nat} (b : BadEven n) : 374 < n := by
  obtain ⟨lo,⟨i,e⟩,no⟩ := b
  by_contra! smallN
  let k : Fin 186 := ⟨i-2,by omega⟩
  have idn : n=4+2*k.val := by unfold k; simp;omega
  obtain ⟨hp,hq,le⟩ := certificate k
  exact no _ _ hp hq (by omega)

theorem before {p : Program16} (h : subtable p) (t : Nat) :
    (∃ i, i < t ∧ Stops (step p) start i) ∨
    iter (step p) start t=some (trace t) := by
  induction t with
  | zero => exact Or.inr rfl
  | succ t ih =>
    rcases ih with ⟨i,lt,stop⟩|ok
    · exact Or.inl ⟨i,by omega,stop⟩
    rcases h.1 (trace t).1 ((trace t).2 0) with cut|same
    · exact Or.inl ⟨t,by omega,trace t,ok,by unfold step;rw [cut];rfl⟩
    right
    change (iter (step p) start t).bind (step p)=_
    rw [ok]
    change step p (trace t)=some (trace (t+1))
    rw [show trace (t+1)=go (trace t) from runAdd start t 1]
    unfold step
    rw [same]
    cases ht : table (trace t).1 ((trace t).2 0) with
    | mk w pair =>
      rcases pair with ⟨d,q⟩
      unfold go
      rw [ht]
      rfl

theorem forced {p : Program16} (h : subtable p) :
    ∃ t, t ≤ 185 ∧ Stops (step p) start t := by
  obtain ⟨q,b,cut⟩ := h.2
  obtain ⟨t,le,eq,eb⟩ := coverage q b
  rcases before h t with ⟨i,lt,stop⟩|ok
  · exact ⟨i,by omega,stop⟩
  exact ⟨t,le,trace t,ok,by unfold step;rw [eq,eb,cut];rfl⟩

theorem violates {p : Program16} (h : subtable p) :
    ¬ (∀ t, Stops (step p) start t → ∃ n, BadEven n ∧ n ≤ 2*t+4) := by
  intro bound
  obtain ⟨t,le,hit⟩ := forced h
  obtain ⟨n,b,limit⟩ := bound t hit
  have := lower b
  omega
end QuickStream.Deletion
#print axioms QuickStream.Deletion.coverage
#print axioms QuickStream.Deletion.lower
#print axioms QuickStream.Deletion.forced
#print axioms QuickStream.Deletion.violates
