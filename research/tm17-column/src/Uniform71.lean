import Sample71
import Mathlib.NumberTheory.Bertrand
/-! A uniform state bound cannot work for every prime column, even
if at each new column the unary tester may be built from scratch. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace TM17.Column

def width (r : ℕ) := (2*r+3)*(2*r+1)

/-- A state repetition in an odd prefix propagates along every later
length, including the index of a prime and of one of its multiples. -/
theorem largeCount (r : ℕ) (D : ℕ → Prop) (u : Unary r (width r) D)
    (h : ∀ i, i ≤ width r → (D i ↔ (oddAt i).Prime)) : False := by
  obtain ⟨s,f,out,step,read⟩ := u
  obtain ⟨i,j,lt,e⟩ : ∃ i j : ℕ, i < j ∧ j ≤ r ∧ s i = s j := by
    obtain ⟨i,j,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (r+1) => s i.val) (by simp)
    rcases lt_trichotomy i.val j.val with l|l|l
    · exact ⟨i,j,l,by omega,e⟩
    · exact (ne (Fin.ext l)).elim
    exact ⟨j,i,l,by omega,e.symm⟩
  obtain ⟨cap,e⟩ := e
  let d := j-i
  have dl : 1 ≤ d := by unfold d;omega
  have du : d ≤ r := by unfold d;omega
  obtain ⟨p,hp,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul (2*r+3) (by omega)
  obtain ⟨a,ha⟩ := hp.odd_of_ne_two (by omega)
  let b := a-1
  have base : oddAt b=p := by unfold oddAt b;omega
  have start : i ≤ b := by unfold b;omega
  have ub : b ≤ 2*r+1 := by unfold b;omega
  have last : b + p*d ≤ width r := by
    have z := Nat.mul_le_mul hi du
    unfold width
    nlinarith
  have rep (m : ℕ) (hm : m ≤ p) : s b = s (b + m*d) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have u := Nat.mul_le_mul_right d hm
      have eq : j+(b+m*d-i)=b+(m+1)*d := by rw [Nat.succ_mul];unfold d;omega
      have k := carry (t:=b+m*d-i) step lt.le (by omega) e
      rw [eq,show i+(b+m*d-i)=b+m*d by omega] at k
      exact (ih (by omega)).trans k
  have eq := rep p le_rfl
  have baseLe : b ≤ width r := by omega
  have first := (read b baseLe).mp ((h b baseLe).mpr (base ▸ hp))
  rw [eq] at first
  have bad := (h _ last).mp ((read _ last).mpr first)
  have mult : oddAt (b+p*d)=p+p*(2*d) := by
    unfold oddAt at base ⊢
    nlinarith
  have div : p ∣ oddAt (b+p*d) := by
    rw [mult]
    exact dvd_add dvd_rfl (dvd_mul_right _ _)
  exact (Nat.prime_def_lt'.mp bad).2 p hp.two_le
    (by rw [mult];have := Nat.mul_pos hp.pos (by omega : 0 < 2*d);omega) div

theorem noUniform {k : ℕ} {M : Machine k} {e z : Fin k} (v : Valid M e z)
    (r N : ℕ) :
    ∃ q>N, q.Prime ∧ ∀ D, Unary r (width r) D →
      ∃ i ≤ width r, ¬ Gate M e (oddAt i) q (D i) := by
  obtain ⟨q,hq,pr,g⟩ := manyGaps (oddAt (width r)) N
  refine ⟨q,hq,pr,?_⟩
  intro D u
  by_contra! w
  exact largeCount r D u (fun i hi =>
    column v (by unfold oddAt;omega) (by unfold oddAt;omega) pr g (w i hi))

end TM17.Column
#print axioms TM17.Column.largeCount
#print axioms TM17.Column.noUniform
