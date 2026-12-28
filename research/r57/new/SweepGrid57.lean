import SweepPath57
/-! Alternating, rewriting passes on a homogeneous interval.
Each pass has its own local relation. Left-moving rules exchange
the roles of their right and left states. End control may inspect
the entire record of both endpoints together. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Goldbach18.Sweep57
variable {σ : Type} {m k n : ℕ}

abbrev Cut (k m : ℕ) := Fin m → Fin k

structure Grid (σ : Type) (k m : ℕ) where
  init : σ
  final : σ → Prop
  rule : Fin m → Fin k → Fin k → σ → σ → Prop
  accept : Cut k m → Cut k m → Prop

namespace Grid
variable (g : Grid σ k m)

/-- A rectangular history, indexed first by space and then by pass.
The state vectors live at the n+1 cuts. The symbols live in the n cells. -/
def Valid (n : ℕ) : Prop :=
  ∃ (q : ℕ → Cut k m) (t : ℕ → ℕ → σ), g.accept (q 0) (q n) ∧
    (∀ i, i < n → t i 0 = g.init) ∧
    (∀ i, i < n → g.final (t i m)) ∧
    ∀ a : Fin m, ∀ i, i < n →
      g.rule a (q i a) (q (i+1) a) (t i a.val) (t i (a.val+1))

def Column (x y : Cut k m) : Prop :=
  ∃ h : ℕ → σ, h 0 = g.init ∧ g.final (h m) ∧
    ∀ a : Fin m, g.rule a (x a) (y a) (h a.val) (h (a.val+1))

theorem horizontal : g.Valid n ↔ ∃ x y, g.accept x y ∧ Path g.Column n x y := by
  constructor
  · rintro ⟨q, t, ok, l, u, step⟩
    exact ⟨_, _, ok, q, rfl, rfl, fun i hi =>
      ⟨t i, l i hi, u i hi, fun a => step a i hi⟩⟩
  rintro ⟨_, _, ok, q, rfl, rfl, e⟩
  have get (a : Fin n) := e a.val a.isLt
  unfold Column at get
  choose t h using get
  let tape (i : ℕ) := if b : i < n then t ⟨i,b⟩ else fun _ => g.init
  have read (i : ℕ) (b : i < n) : tape i = t ⟨i,b⟩ := dite_eq_left b
  refine ⟨q, tape, ok, ?_, ?_, ?_⟩
  · intro i hi
    rw [read i hi]
    exact (h ⟨i,hi⟩).1
  · intro i hi
    rw [read i hi]
    exact (h ⟨i,hi⟩).2.1
  intro a i hi
  rw [read i hi]
  exact (h ⟨i,hi⟩).2.2 a

theorem extend (h : g.Valid n) (w : k^m ≤ n) :
    ∃ d, 0 < d ∧ d ≤ k^m ∧ ∀ c, g.Valid (n+c*d) := by
  obtain ⟨x, y, ok, p⟩ := g.horizontal.mp h
  have count : Fintype.card (Cut k m) = k^m := by simp [Cut]
  obtain ⟨d, hd, l, run⟩ := pump p (by rwa [count])
  exact ⟨d,hd,by rwa [count] at l, fun c => g.horizontal.mpr ⟨x,y,ok,run c⟩⟩

/-- If an accepting rectangle is too wide, its identical end data
can also support an explicitly bounded composite length parameter. -/
theorem composite {p : ℕ} (hp : 4 ≤ p) (run : g.Valid (p-3)) (w : k^m ≤ p-3) :
    ∃ q, p < q ∧ q ≤ p+p*k^m ∧ p ∣ q ∧ ¬q.Prime ∧ g.Valid (q-3) := by
  obtain ⟨d, hd, l, wider⟩ := g.extend run w
  have div : p ∣ p+p*d := dvd_add (dvd_refl p) (dvd_mul_right p d)
  have gt : p < p+p*d := Nat.lt_add_of_pos_right (Nat.mul_pos (by omega) hd)
  refine ⟨p+p*d, gt, Nat.add_le_add_left (Nat.mul_le_mul_left p l) _, div, ?_, ?_⟩
  · intro h
    rcases (Nat.dvd_prime h).mp div with e|e <;> omega
  rw [show p+p*d-3=p-3+p*d by omega]
  exact wider p

end Grid
end Goldbach18.Sweep57
#print axioms Goldbach18.Sweep57.Grid.horizontal
#print axioms Goldbach18.Sweep57.Grid.extend
#print axioms Goldbach18.Sweep57.Grid.composite
