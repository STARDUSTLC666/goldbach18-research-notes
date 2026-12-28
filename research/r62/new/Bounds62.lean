import Change62
import SliceUnion61
import FlowParity56
/-! Malformed halts and collisions with incompatible possible output lengths. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace Goldbach18.Change62
open Cross49 Seed54 Patch60 Rise56
variable {k p q a b n m : ℕ} {M : Machine k} {o z : Fin k} {x : Config k}

def Terminates (p q : ℕ) := Silent p q ∨ (p+q)%2=1
def lo (p q : ℕ) := if Silent p q then p+q else p+q+2
def hi (p q : ℕ) := if Silent p q then p+q else p+q+6
def ClashAt (p q n a b m : ℕ) := Terminates p q ∧
  ((p+q)%2 ≠ (a+b)%2 ∨ hi p q < lo a b ∨ (p=a ∧ q=b ∧ n≠m))
instance (p q n a b m : ℕ) : Decidable (ClashAt p q n a b m) := by
  unfold ClashAt Terminates; infer_instance

theorem upper (v : Valid M o z) (hp : 1≤p) (hq : 2≤q) (h : Terminates p q) :
    ∃ n d, d≤hi p q ∧ run M (pair o p q) n=some (output z d) := by
  unfold hi
  split
  next u =>
    obtain ⟨t,r⟩ := terminal v (silent.mp u) hp hq
    exact ⟨t,_,le_rfl,r⟩
  next u => exact odd_closes v hp hq (h.resolve_left u)

theorem lower (v : Valid M o z) (hp : 1≤p) (hq : 2≤q) {d : ℕ}
    (r : run M (pair o p q) n=some (output z d)) :
    lo p q ≤ d ∧ (p+q)%2=d%2 := by
  obtain ⟨w,e⟩ := finish v p q hp hq r (v.stops _)
  have y := Unit51.length_eq e
  unfold lo
  split
  · omega
  next u =>
    have ne : d ≠ p+q := by
      intro eq
      rw [eq] at r
      exact u (silent.mpr (must_quiet v hp hq r))
    omega

theorem conflict (v : Valid M o z) (hp : 1≤p) (hq : 2≤q) (ha : 1≤a) (hb : 2≤b)
    (c : ClashAt p q n a b m)
    (r : run M (pair o p q) n=some x) (s : run M (pair o a b) m=some x) : False := by
  obtain ⟨t,d,w,e⟩ := upper v hp hq c.1
  obtain ⟨j,h,g⟩ := after (v.stops _) e r
  have other : run M (pair o a b) (m+j)=some (output z d) := by
    rw [run_add,s]
    exact g
  have first := lower v hp hq e
  have second := lower v ha hb other
  rcases c.2 with u|u|⟨rfl,rfl,u⟩
  · omega
  · omega
  have := (same v e other).1
  omega

def Malformed (x : Config k) (i : ℤ) :=
  (i ≤ 0 ∧ x.2 i ≠ decide (i = -1)) ∨
  (1 ≤ i ∧ x.2 i=false ∧ x.2 (i+1)=true)
instance (x : Config k) (i : ℤ) : Decidable (Malformed x i) := by
  unfold Malformed;infer_instance

theorem mismatch (v : Valid M o z) (hp : 1≤p) (hq : 2≤q)
    (r : run M (pair o p q) n=some x) (stop : step M x=none)
    {i : ℤ} (bad : Malformed x i) : False := by
  obtain ⟨w,eq⟩ := finish v p q hp hq r stop
  rw [eq] at bad
  rcases bad with ⟨x,y⟩|⟨x,y,t⟩
  · apply y
    simp only [output,decide_eq_decide]
    omega
  simp only [output,decide_eq_false_iff_not,decide_eq_true_eq] at y t
  omega

end Goldbach18.Change62
#print axioms Goldbach18.Change62.upper
#print axioms Goldbach18.Change62.lower
#print axioms Goldbach18.Change62.conflict
#print axioms Goldbach18.Change62.mismatch
