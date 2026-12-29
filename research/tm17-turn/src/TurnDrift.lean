import TurnPath
/-! The right-hand composite 9 is accidentally processed as a new
left-hand input. The consecutive failures 9 and 8 leave two ones,
so the prime 7 starts F on a blank suffix. -/
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 9000
namespace TM17.Turn
open Split (testTime mark)

def blocked (p : ℕ) (l : Bits) :=
  gate 9 2 (back p l) []

def tailBits (p : ℕ) (l : Bits) :=
  true::true::false::one 8 (false::back p l)

def drift (p i : ℕ) (l : Bits) : Tape 17 :=
  ⟨5,zero i (tailBits p l),false,[]⟩

theorem stuck (p : ℕ) (l : Bits) :
    Go table 517 (blocked p l) (drift p 0 l) := by
  have g := turn 9 2 (by decide) (by decide) (by decide) (back p l) []
  have a := (test (n:=8) (by decide) (back p l) [true]).2
  rw [show mark 8=3 by decide +kernel] at a
  have h := turn 8 3 (by decide) (by decide) (by decide) (back p l) [true]
  have b := (test (n:=7) (by decide) (back p l) [true,true]).2
  rw [show mark 7=0 by decide +kernel] at b
  have post : Go table 5 (gate 7 0 (back p l) [true,true]) (drift p 0 l) := rfl
  exact ((((g.plus a).plus h).plus b).plus post).time (by decide +kernel)

theorem failure {p : ℕ} (hp : p.Prime) (l : Bits) :
    Go table (probe p 9+testTime 9) (point p 9 l []) (blocked p l) := by
  have g := (test (n:=9) (by decide) (back p l) []).2
  rw [show mark 9=2 by decide +kernel] at g
  exact (leftPrime hp (by decide : 2≤9) l []).plus g

theorem miss : run table (blank 2) 11508913=some (view (blocked 89 [])) := by
  have h : 11101838+(probe 89 9+testTime 9)=11508913 := by decide +kernel
  rw [←h,run_add,fromBlank,Option.bind_some]
  exact iterate_sound (failure (by decide +kernel : Nat.Prime 89) [])

theorem drifting (i : ℕ) :
    run table (blank 2) (11509430+i)=some (view (drift 89 i [])) := by
  induction i with
  | zero =>
    rw [show 11509430+0=11508913+517 by omega,run_add,miss,Option.bind_some]
    exact iterate_sound (stuck 89 [])
  | succ i ih =>
    rw [←Nat.add_assoc,run_add,ih,Option.bind_some]
    exact iterate_sound (show Go table 1 (drift 89 i []) (drift 89 (i+1) []) from rfl)

theorem markVisible (i j : ℕ) (le : j≤i) :
    (view (drift 89 i [])).2 (.negSucc j)=true ↔ i=j := by
  change (rep false i (tailBits 89 []))[j]?.getD false=true ↔ _
  rw [read_rep]
  constructor
  · rintro (h|h)
    · cases h.2
    · omega
  · rintro rfl
    exact Or.inr ⟨le,by rw [Nat.sub_self]; rfl⟩

theorem distinct {j i : ℕ} (lt : j<i) :
    run table (blank 2) j ≠ run table (blank 2) i := by
  intro h
  have he : run table (blank 2) (11509430+j)=run table (blank 2) (11509430+i) := by
    rw [Nat.add_comm _ j,Nat.add_comm _ i,run_add,run_add _ _ i,h]
  rw [drifting,drifting,Option.some.injEq] at he
  have blink := (markVisible j j le_rfl).mpr rfl
  rw [he] at blink
  exact (Nat.ne_of_gt lt) ((markVisible i j lt.le).mp blink)

theorem total : ∀ s : Fin 17, ∀ b, (act table s b).isSome=true := by decide +kernel

theorem never (c : Config 17) : step table c≠none := by
  have h := total c.1 (c.2 0)
  unfold step act at *
  cases h' : if c.2 0 then (table c.1).2 else (table c.1).1 with
  | none => rw [h'] at h; contradiction
  | some _ => simp [h']

end TM17.Turn
#print axioms TM17.Turn.stuck
#print axioms TM17.Turn.miss
#print axioms TM17.Turn.drifting
#print axioms TM17.Turn.distinct
#print axioms TM17.Turn.never
