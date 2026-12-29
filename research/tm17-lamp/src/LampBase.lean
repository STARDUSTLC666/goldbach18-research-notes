import PhaseBlank
import PhaseGoal
import PhaseShift
/-! Delete the unused P in Phase17. The three variable instructions are
C0, D1 and C1 in order of first use on the successful startup.
The embedding keeps the old labels to reuse the trial theorems. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace TM17.Phase.Lamp
abbrev Op := Option (Move 17)
def ok (o : Op) : Prop := (o.map fun a => a.2.2) ≠ some 15
instance (o : Op) : Decidable (ok o) := by unfold ok;infer_instance
def fill (u v w : Op) : Free := ⟨(u,w),v,(none,none)⟩
def core (u v w : Op) := table (fill u v w)
def fire : Op := some (true,false,16)
def turn : Op := some (true,false,2)
def join : Op := some (false,false,9)
def winner := fill fire turn join

/-- Only the local pattern 000[B head at final 0]11110 is tested. -/
def seen (x : Config 17) : Bool :=
  x.1==1 && !x.2 0 && !x.2 (-1) && !x.2 (-2) &&
  x.2 1 && x.2 2 && x.2 3 && x.2 4 && !x.2 5

theorem atEntry {p : ℕ} (hp : 3≤p) (l r : Bits) :
    seen (view (point p 3 l r))=true := by
  obtain ⟨b,rfl⟩ : ∃ b,p=b+3 := ⟨p-3,by omega⟩
  rfl

/-- Locked entries are not inspected by an accepting prefix check.
The last parameter counts configurations including the current one. -/
def exclude (m : Machine 17) (locked : Fin 17 → Bool → Bool) : ℕ → Tape 17 → Bool
  | 0,_ => true
  | n+1,x =>
    if seen (view x) || locked x.s x.here then false
    else match finiteStep m x with
    | none => true
    | some y => exclude m locked n y

def avoids (m : Machine 17) (k : ℕ) :=
  ∀ t<k, ∀ y, run m (blank 2) t=some y → seen y≠true

theorem certify {m v : Machine 17} {b : Fin 17 → Bool → Bool} {k : ℕ}
    (agree : ∀ j x, b j x=false → act m j x=act v j x)
    (trace : exclude m b k (vacant 2)=true) : avoids v k := by
  have aux (n : ℕ) (x : Tape 17) (chk : exclude m b n x=true) (t : ℕ)
      (lt : t<n) (z : Config 17) (g : run v (view x) t=some z) : seen z≠true := by
    induction n generalizing x t with
    | zero => omega
    | succ n ih =>
      rw [exclude] at chk
      split at chk
      · contradiction
      rename_i d
      have left : seen (view x)≠true := fun h => d (by rw [h];rfl)
      have right : b x.s x.here=false := by
        cases h : b x.s x.here
        · rfl
        exact (d (by simp [h])).elim
      cases t with
      | zero =>
        obtain rfl : view x=z := Option.some.inj g
        exact left
      | succ t =>
        rw [show t+1=1+t by omega,run_add] at g
        have eq : finiteStep m x=finiteStep v x :=
          congrArg (Option.map (moveTape x)) (agree x.s x.here right)
        cases e : finiteStep m x with
        | none =>
          have a : act v x.s x.here=none := Option.map_eq_none_iff.mp (eq.symm.trans e)
          have no : run v (view x) 1=none := by
            change (act v x.s x.here).map _=none
            rw [a];rfl
          rw [no] at g
          contradiction
        | some u =>
          rw [e] at chk
          have u1 : Go v 1 x u := eq.symm.trans e
          rw [iterate_sound u1,Option.bind_some] at g
          exact ih u chk t (by omega) g
  intro t h z g
  rw [←view_vacant] at g
  exact aux k _ trace t h z g

def twoLocks (s : Fin 17) (b : Bool) := (s==2 || s==3) && b
def oneLock (s : Fin 17) (b : Bool) := s==2 && b
def unlocked (_ : Fin 17) (_ : Bool) := false

theorem first (u v w : Op) (s : Fin 17) (b : Bool) (e : twoLocks s b=false) :
    act (core u none none) s b=act (core u v w) s b := by
  fin_cases s <;> cases b <;> first | rfl | contradiction

theorem second (u v w : Op) (s : Fin 17) (b : Bool) (e : oneLock s b=false) :
    act (core u v none) s b=act (core u v w) s b := by
  fin_cases s <;> cases b <;> first | rfl | contradiction

theorem certifyAll {m : Machine 17} {k : ℕ} (h : exclude m unlocked k (vacant 2)=true) :
    avoids m k := certify (fun _ _ _ => rfl) h
end TM17.Phase.Lamp
#print axioms TM17.Phase.Lamp.certify
