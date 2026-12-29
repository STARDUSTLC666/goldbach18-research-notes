import Task16
import Decode17
/-! A total 16-state machine and a two-cell test.
The 17-state source is dukedomlyx's verified machine (18907f35). The
present machine redirects the only edge into O, to B. The stopping
condition becomes a test on the head and its immediate left neighbour.
This is not the halt condition in the public 16-state problem. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace TM17.Local16
open Bound16
open ZeroStart.Glory (machine certified)
open RowClock (trace f Least)

def project : Fin 17 → Fin 16
  | 14 => 2
  | 15 => 14
  | 16 => 15
  | i => ⟨i.val % 16,Nat.mod_lt _ (by decide)⟩

def lower (c : Config 17) : Config 16 := (project c.1,c.2)
def move (u : Move 17) : Move 16 := (u.1,u.2.1,project u.2.2)
abbrev path16 := run quotient16 (blank 0)
def signal (x : Config 16) := x.1=15 ∧ x.2 0=true ∧ x.2 (-1)=false
def Event (t : ℕ) := ∃ x, path16 t=some x ∧ signal x

theorem original : ref=machine := by
  funext i
  revert i
  decide +kernel

theorem squares : ∀ i b, (act machine i b).isSome=true →
    act quotient16 (project i) b=(act machine i b).map move := by decide +kernel

theorem erased {x y : Config 17} (h : f x=some y) :
    step quotient16 (lower x)=some (lower y) := by
  change Option.map _ (act machine x.1 (x.2 0)) = some y at h
  obtain ⟨⟨w,d,j⟩,g,rfl⟩ := Option.map_eq_some_iff.mp h
  change Option.map _ (act quotient16 (project x.1) (x.2 0))=_
  rw [squares _ _ (by rw [g];rfl),g]
  rfl

theorem projects {t : ℕ} {x : Config 17} (h : trace t=some x) :
    path16 t=some (lower x) := by
  induction t generalizing x with
  | zero =>
    change some ZeroStart.Glory.blank = some x at h
    cases h;rfl
  | succ t ih =>
    change (trace t).bind f = some x at h
    obtain ⟨c,r,z⟩ := Option.bind_eq_some_iff.mp h
    change (path16 t).bind (step quotient16)=_
    rw [ih r,Option.bind_some]
    exact erased z

theorem exit : ∀ i b, act machine i b=none ↔ i=14 ∧ b=false := by decide +kernel
theorem incoming : ∀ i b,
    ((act machine i b).map (fun u => u.2.2))=some 14 ↔ project i=15 ∧ b=true := by
  decide +kernel

theorem signalIff {x y : Config 17} (h : f x=some y) :
    signal (lower x) ↔ f y=none := by
  change Option.map _ (act machine x.1 (x.2 0))=some y at h
  have next : y.1=14 ↔ project x.1=15 ∧ x.2 0=true := by
    rw [← incoming]
    obtain ⟨⟨w,d,j⟩,u,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [u]
    simp
  change _ ↔ Option.map _ (act machine y.1 (y.2 0))=none
  rw [Option.map_eq_none_iff,exit,next]
  change (project x.1=15 ∧ x.2 0=true ∧ x.2 (-1)=false) ↔ _
  have tape (a : project x.1=15) (b : x.2 0=true) : y.2 0=x.2 (-1) := by
    have eq : ∀ j, project j=15 → j=16 := by decide +kernel
    rw [eq x.1 a,b] at h
    have j := Option.some.inj h
    rw [←j]
    rfl
  constructor
  · rintro ⟨a,b,g⟩; exact ⟨⟨a,b⟩,(tape a b).trans g⟩
  · rintro ⟨⟨a,b⟩,g⟩; exact ⟨a,b,(tape a b).symm.trans g⟩

end TM17.Local16
