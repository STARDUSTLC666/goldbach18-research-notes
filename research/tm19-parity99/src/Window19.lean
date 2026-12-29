import Lower19
/-! A second, independent lower bound for exact-time detection.
Writes on the data block are arbitrary, and the successful case need
not perform a prescribed return. No condition on zero/left returns. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace TM19.Window
open ZeroStart
variable {σ : Type}
def Ray (m : Rules σ) (s : σ) : ℕ → σ → Prop
  | 0,t => s=t
  | k+1,t => ∃ u w, Ray m s k u ∧ m u true = some (w,true,t)

structure Closed (m : Rules σ) (old : σ → Prop) : Prop where
  zero : ∀ s, old s → m s false ≠ none
  enter : ∀ s t, old s → m s false = some (true,true,t) → old t
  scan : ∀ s w t, old s → m s true = some (w,true,t) → old t

variable {m : Rules σ} {old : σ → Prop}
theorem stays (h : Closed m old) {s t : σ} {k : ℕ} (a : old s) (p : Ray m s k t) :
    old t := by
  induction k generalizing t with
  | zero => exact (show s=t from p) ▸ a
  | succ k ih =>
    obtain ⟨u,w,b,c⟩ := p
    exact h.scan _ _ _ (ih b) c

theorem edge (h : Closed m old) {x s b y : σ} {k : ℕ}
    (first : m x false = some (true,true,s))
    (short : m x true = some (true,true,b)) (o : old b)
    (yes : Ray m s (k+1) y) (halt : m y false = none)
    (no : ¬Ray m s (k+2) y) :
    ∃ v, ¬old x ∧ ¬old v ∧ ¬old y ∧ x≠v ∧ x≠y ∧ v≠y := by
  have fy : ¬old y := fun t => h.zero _ t halt
  have fx : ¬old x := fun t => fy (stays h (h.enter _ _ t first) yes)
  obtain ⟨v,w,go,last⟩ := yes
  have fv : ¬old v := fun t => fy (h.scan _ _ _ t last)
  refine ⟨v,fx,fv,fy,?_,?_,?_⟩
  · intro e
    subst x
    have eq : b=y := congrArg (fun c => c.2.2) (Option.some.inj (short.symm.trans last))
    exact fy (eq ▸ o)
  · intro e
    subst x
    rw [first] at halt
    contradiction
  · intro e
    subst v
    exact no ⟨y,w,⟨y,w,go,last⟩,last⟩

theorem unique {s t u : σ} {k : ℕ} (h : Ray m s k t) (g : Ray m s k u) : t=u := by
  induction k generalizing t u with
  | zero => exact (show s=t from h).symm.trans g
  | succ k ih =>
    obtain ⟨v,_,a,b⟩:=h
    obtain ⟨w,_,c,d⟩:=g
    have vw := ih a c
    subst w
    exact congrArg (fun z => z.2.2) (Option.some.inj (b.symm.trans d))

end TM19.Window

namespace TM19.Online
open S TM19.Window
theorem closure : Closed prog old := by
  constructor
  · intro s a
    cases s <;> simp_all [prog,old]
  · intro s t a hit
    cases s <;> simp_all [prog,old] <;> subst t <;> simp
  · intro s w t a hit
    cases s <;> simp_all [prog,old] <;> obtain ⟨_,rfl⟩ := hit <;> simp

theorem readPair (k : ℕ) : Ray prog Y (2*k) Y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ]
    exact ⟨Z,true,⟨Y,true,ih,rfl⟩,rfl⟩

theorem witness (k : ℕ) :
    ∃ v, ¬old X ∧ ¬old v ∧ ¬old Y ∧ X≠v ∧ X≠Y ∧ v≠Y := by
  have short : old B := by simp [old]
  have p := readPair (k+1)
  rw [Nat.mul_succ] at p
  apply edge closure (s:=Y) (k:=2*k+1) rfl rfl short p rfl
  intro h
  have yz : Y=Z := unique h ⟨Y,true,p,rfl⟩
  contradiction

end TM19.Online
#print axioms TM19.Window.edge
#print axioms TM19.Online.witness
