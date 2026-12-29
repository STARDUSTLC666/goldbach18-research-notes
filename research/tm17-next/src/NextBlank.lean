import NextCore
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
/-! Every blank orbit of the fixed Next table admits an explicit tail.
All instructions that will ever be used first occur by time three. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace TM17.Next.Blank

def delay : Fin 17 → ℕ
  | 1 => 1
  | 2 => 3
  | 3 => 2
  | 4 => 2
  | 6 => 1
  | 8 => 1
  | 10 => 1
  | 12 => 1
  | 15 => 1
  | 16 => 2
  | _ => 0

def two (n : ℕ) : Tape 17 :=
  if n%2=0 then ⟨12,[],false,[false]⟩ else ⟨1,[false],false,[]⟩

def remain (d : ℕ) : ℕ → Bits
  | 0 => zero d []
  | 1 => zero (d-1) []
  | _ => []

def tail (s : Fin 17) (n : ℕ) : Tape 17 :=
  match s with
  | 0 => R 0 (one n []) []
  | 1 => two n
  | 2 => R 11 (zero n [true,false]) []
  | 3 => L 14 [] (one n [true])
  | 4 => R 0 (one n [false,false]) []
  | 5 => R 5 (one n []) []
  | 6 => L 7 [] (zero n [true])
  | 7 => L 7 [] (zero n [])
  | 8 => R 0 (one n [false]) []
  | 9 => R 9 (zero n []) []
  | 10 => R 13 (one n [false]) []
  | 11 => R 11 (zero n []) []
  | 12 => two (n+1)
  | 13 => R 13 (one n []) []
  | 14 => L 14 [] (one n [])
  | 15 => ⟨9,zero n [],false,remain 1 n⟩
  | _ => ⟨9,zero n [],false,remain 2 n⟩

theorem enter : ∀ s, Go machine (delay s) (vacant s) (tail s 0) := by
  unfold Go
  decide +kernel

theorem twoStep (n : ℕ) : Go machine 1 (two n) (two (n+1)) := by
  unfold two
  split <;> split <;> first | rfl | omega

theorem next (s : Fin 17) (n : ℕ) : Go machine 1 (tail s n) (tail s (n+1)) := by
  fin_cases s <;> first | rfl | exact twoStep n | exact twoStep (n+1) | (rcases n with _|_|n <;> rfl)

theorem orbit (s : Fin 17) (n : ℕ) :
    run machine (blank s) (delay s+n)=some (view (tail s n)) := by
  rw [←view_vacant]
  apply iterate_sound
  change Go machine (delay s+n) (vacant s) (tail s n)
  induction n with
  | zero => exact enter s
  | succ n ih => exact (ih.plus (next s n))

def pick (s : Fin 17) (n : ℕ) := if s=1 ∨ s=12 then n%2 else 0

theorem small (s : Fin 17) (n : ℕ) : delay s+pick s n≤3 := by
  have d : ∀ q, delay q+(if q=1 ∨ q=12 then 1 else 0)≤3 := by decide +kernel
  exact (Nat.add_le_add_left (by unfold pick;split <;> omega) _).trans (d s)

theorem same (s : Fin 17) (n : ℕ) :
    (tail s (pick s n)).s=(tail s n).s ∧ (tail s (pick s n)).here=(tail s n).here := by
  fin_cases s <;> try exact ⟨rfl,rfl⟩
  · change (two (n%2)).s=(two n).s ∧ (two (n%2)).here=(two n).here
    simp [two]
  · change (two (n%2+1)).s=(two (n+1)).s ∧ (two (n%2+1)).here=(two (n+1)).here
    rw [show two (n%2+1)=two (n+1) by
      unfold two
      rw [show (n%2+1)%2=(n+1)%2 by omega]]
    exact ⟨rfl,rfl⟩

theorem sampled (s : Fin 17) (t : ℕ) {x : Config 17} (path : run machine (blank s) t=some x) :
    ∃ j≤3, ∃ y, run machine (blank s) j=some y ∧ y.1=x.1 ∧ y.2 0=x.2 0 := by
  by_cases h : t<delay s
  · exact ⟨t,by have := small s 0; omega,x,path,rfl,rfl⟩
  obtain ⟨n,rfl⟩ : ∃ n,t=delay s+n := ⟨t-delay s,by omega⟩
  rw [orbit] at path
  obtain rfl := Option.some.inj path
  exact ⟨_,small s n,_,orbit s (pick s n),same s n⟩

end TM17.Next.Blank
#print axioms TM17.Next.Blank.orbit
#print axioms TM17.Next.Blank.sampled
