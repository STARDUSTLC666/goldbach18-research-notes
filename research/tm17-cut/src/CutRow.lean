import CutPair
/-! Conditional search using the physical unbounded-tape semantics.
Interfaces may include additional tape data or more than one permissible
representation. Each row chooses a new cutoff independently. -/
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace TM17.Cut
variable {k : ℕ}
abbrev Layout (k : ℕ) := ℕ → ℕ → Config k → Prop

def ready (C : Layout k) (n : ℕ) (x : Config k) :=
  ∃ p, C n p x ∧ covers n p

def stops (m : Machine k) (x : Config k) :=
  ∃ t z, run m x t=some z ∧ step m z=none

def liftRow (m : Machine k) (C : Layout k) (n : ℕ) (x : Config k) :=
  ∃ d y, 0<d ∧ run m x d=some y ∧ ready C (n+2) y

structure Local (m : Machine k) (C : Layout k) : Prop where
  raise : ∀ {n p x}, 6≤n → 2∣n → C n p x → 3≤p →
      hit n p → liftRow m C n x
  again : ∀ {n p x}, 6≤n → 2∣n → C n p x → 3≤p → ¬hit n p →
    ∃ q d y, (q=p-1 ∨ (q=p-2 ∧ p%2=1)) ∧ run m x d=some y ∧ C n q y
  endAt : ∀ {n p x}, 6≤n → 2∣n → C n p x → p≤2 → stops m x

variable {m : Machine k} {C : Layout k} {n : ℕ} {x y : Config k}

theorem along {t : ℕ} (g : run m x t=some y) (h : stops m y) : stops m x := by
  obtain ⟨u,z,r,b⟩ := h
  exact ⟨t+u,z,by rw [run_add,g,Option.bind_some,r],b⟩

theorem alongRow {t : ℕ} (g : run m x t=some y) (h : liftRow m C n y) :
    liftRow m C n x := by
  obtain ⟨u,z,pos,r,b⟩ := h
  exact ⟨t+u,z,by omega,by rw [run_add,g,Option.bind_some,r],b⟩

theorem finish (L : Local m C) (hn : 6≤n) (he : 2∣n) (r : ready C n x) :
    (hasPair n → liftRow m C n x) ∧ (¬hasPair n → stops m x) := by
  obtain ⟨p,shape,cut⟩ := r
  induction p using Nat.strong_induction_on generalizing x with
  | ind p ih =>
    by_cases small : p≤2
    · exact ⟨fun ok => (ended small (cut ok)).elim,fun _ => L.endAt hn he shape small⟩
    by_cases both : hit n p
    · obtain ⟨a,b,u,v,e,_⟩ := top hn he both
      exact ⟨fun _ => L.raise hn he shape (by omega) both,
        fun bad => (bad ⟨a,b,u,v,e⟩).elim⟩
    obtain ⟨q,t,y,skip,h,atY⟩ := L.again hn he shape (by omega) both
    have next := ih q (by omega) atY (keeps cut both skip)
    exact ⟨fun ok => alongRow h (next.1 ok),fun bad => along h (next.2 bad)⟩

end TM17.Cut
#print axioms TM17.Cut.finish
