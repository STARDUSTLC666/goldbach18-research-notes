import LampBase
/-! Finite checks on partial machines. At the initial label C only
C0=1LQ can continue to a useful free instruction within the window. -/
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 26000
namespace TM17.Phase.Lamp

def toC (v : Op) := (v.map fun a => a.2.2) = some 2
instance (v : Op) : Decidable (toC v) := by unfold toC;infer_instance

theorem cleanFirst (u : Op) (h : ok u) (bad : u≠fire) :
    exclude (core u none none) twoLocks 117 (vacant 2)=true := by
  have scan : ∀ x d j, ok (some (x,d,j)) → some (x,d,j)≠fire →
      exclude (core (some (x,d,j)) none none) twoLocks 117 (vacant 2)=true := by
    decide +kernel
  rcases u with _|⟨x,d,j⟩
  · rfl
  exact scan x d j h bad

theorem cleanSecond (v : Op) (h : ok v) (bad : ¬toC v) :
    exclude (core fire v none) oneLock 117 (vacant 2)=true := by
  have scan : ∀ x d j, ok (some (x,d,j)) → ¬toC (some (x,d,j)) →
      exclude (core fire (some (x,d,j)) none) oneLock 117 (vacant 2)=true := by
    decide +kernel
  rcases v with _|⟨x,d,j⟩
  · decide +kernel
  exact scan x d j h bad

def check (v w : Op) :=
  exclude (core fire v w) unlocked (if v=turn ∧ w=join then 116 else 117) (vacant 2)

theorem cleanThird (v w : Op) (c : toC v) (h : ok w) : check v w=true := by
  rcases v with _|⟨x,d,j⟩
  · contradiction
  obtain rfl : j=2 := Option.some.inj c
  have scan (a b : Bool) : ∀ f k i, ok (some (f,k,i)) →
      check (some (a,b,2)) (some (f,k,i))=true := by
    cases a <;> cases b <;> decide +kernel
  rcases w with _|⟨f,k,i⟩
  · cases x <;> cases d <;> decide +kernel
  exact scan _ _ _ _ _ h

theorem cut {u v w : Op} (h : ok u) (j : ok v) (k : ok w) :
    avoids (core u v w) (if u=fire ∧ v=turn ∧ w=join then 116 else 117) := by
  by_cases q : u=fire
  · subst u
    simp only [true_and,eq_self]
    by_cases d : toC v
    · exact certifyAll (cleanThird v w d k)
    have v0 : v≠turn := fun z => d (z.symm ▸ (show toC turn from rfl))
    rw [ite_eq_right (fun a => v0 a.1)]
    exact certify (second _ _ _) (cleanSecond v j d)
  rw [ite_eq_right (fun a => q a.1)]
  exact certify (first _ _ _) (cleanFirst u h q)


theorem sharp {u v w : Op} (h : ok u) (j : ok v) (k : ok w)
    {s : Fin 17} (start : s≠15) {p t : ℕ} (big : 3≤p) (le : t≤116)
    {l r : Bits} (entry : run (core u v w) (blank s) t=some (view (point p 3 l r))) :
    s=2 ∧ u=fire ∧ v=turn ∧ w=join ∧ t=116 := by
  obtain rfl : s=2 := (Boot.need (f:=fill u v w) entry).resolve_right start
  have no := cut h j k
  have n : ¬t < (if u=fire ∧ v=turn ∧ w=join then 116 else 117) :=
    fun lt => no t lt _ entry (atEntry big l r)
  split at n
  · rename_i q
    exact ⟨rfl,q.1,q.2.1,q.2.2,by omega⟩
  omega
end TM17.Phase.Lamp
#print axioms TM17.Phase.Lamp.sharp
