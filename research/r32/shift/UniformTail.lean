import TerminalReach
/-! Which pair transitions can persist under every sufficiently long
extension of the second block? -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace SesameDown.Window

/-- The two pairs have the same sum, and all the first components traversed
in decreasing from p to r are composite. -/
def Clear (p q r s : ℕ) : Prop :=
  p+q=r+s ∧ r<p ∧ ∀ i : ℕ, r < i → i≤p → ¬ i.Prime

/-- A prime with a prescribed gap immediately after it. -/
theorem gap_after (p q : ℕ) :
    ∃ n : ℕ, q<n ∧ n.Prime ∧ ∀ j : ℕ, 1 ≤ j → j ≤ p → ¬(n+j).Prime := by
  obtain ⟨n,hn,lt,mod⟩ := Nat.exists_prime_gt_modEq_one q
    (Nat.factorial_pos (p+1)).ne'
  refine ⟨n,lt,hn,?_⟩
  intro j lo hi
  have dvd : 1+j ∣ (p+1).factorial := Nat.dvd_factorial (by omega) (by omega)
  have dz : 1+j ∣ n+j := ((mod.add_right j).dvd_iff dvd).mpr dvd_rfl
  have := hn.two_le
  exact Nat.not_prime_of_dvd_of_lt dz (by omega) (by omega)

private theorem gap_tail (p q b : ℕ) :
    ∃ d : ℕ, b≤d ∧ ∀ j : ℕ, j<p → ¬(q+d+j).Prime := by
  obtain ⟨n,lt,_,h⟩ := gap_after p (b+q)
  refine ⟨n+1-q,by omega,?_⟩
  intro j hj
  rw [show q+(n+1-q)+j=n+(1+j) by omega]
  exact h _ (by omega) (by omega)

variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q r s : ℕ}

/-- A common extension preserves the reachability claim. -/
def Stable (M : Machine k) (o : Fin k) (p q r s : ℕ) : Prop :=
  ∃ b : ℕ, ∀ d : ℕ, b≤d →
    reaches M (pair o p (q+d)) (pair o r (s+d))

variable (a : Laws M o z)
include a

theorem stable_clear (hp : 1 ≤ p) (hq : 2 ≤ q) (hr : 1 ≤ r) (hs : 2 ≤ s)
    (h : Stable M o p q r s) : Clear p q r s := by
  obtain ⟨b,h⟩ := h
  have eq : p+q=r+s := by
    obtain ⟨i,hi,src⟩ := gap_tail p q b
    have f := forced a hp (by omega) src
    have lt := not_below a hr (by omega) (persist a (h i hi) f)
    obtain ⟨j,hj,dst⟩ := gap_tail r s b
    have g := forced a hr (by omega) dst
    have gt := not_below a hp (by omega) (before (h j hj) g)
    omega
  have lt : r < p := by
    obtain ⟨i,hi,dst⟩ := gap_tail r s b
    have g := forced a hr (by omega) dst
    by_contra! le
    have path := h i hi
    by_cases e : p=r
    · subst r
      have t : q=s := by omega
      subst s
      exact no_loop a path g
    have back := chain a hp (by omega : p<r) (by omega) dst
    rw [show s+i+(r-p)=q+i by omega] at back
    exact no_loop a (back.trans path) g
  refine ⟨eq,lt,?_⟩
  intro i ir ip prime
  obtain ⟨n,hn,pn,gap⟩ := gap_after p (b+q+p)
  let d := n-q-(p-i)
  have hd : b≤d := by unfold d;omega
  have stop : Ends M z (pair o r (s+d)) (r+(s+d)) := by
    apply forced a hr (by omega)
    intro j hj
    rw [show s+d+j=n+(i-r+j) by unfold d;omega]
    exact gap _ (by omega) (by omega)
  rw [show r+(s+d)=p+(q+d) by omega] at stop
  have bad := excludes a (by omega : 2 ≤ i) ip (by omega) (before (h d hd) stop)
  rw [show q+d+(p-i)=n by unfold d;omega] at bad
  exact bad ⟨prime,pn⟩

theorem clear_works (hq : 2≤q) (hr : 1≤r) (good : Clear p q r s) :
    reaches M (pair o p q) (pair o r s) := by
  obtain ⟨eq,less,h⟩ := good
  induction p,less using Nat.le_induction generalizing q with
  | base =>
    rw [show s=q+1 by omega]
    exact (a.rules (r+1) q (by omega) hq).2 (fun v => h _ (by omega) le_rfl v.1)
  | succ p hp ih =>
    have step := (a.rules (p+1) q (by omega) hq).2 (fun v => h _ (by omega) le_rfl v.1)
    exact step.trans (ih (q:=q+1) (by omega) (by omega) (fun i lo hi => h i lo (by omega)))

theorem stable_iff (hp : 1 ≤ p) (hq : 2 ≤ q) (hr : 1 ≤ r) (hs : 2 ≤ s) :
    Stable M o p q r s ↔ Clear p q r s := by
  refine ⟨stable_clear a hp hq hr hs,?_⟩
  rintro ⟨eq,lt,no⟩
  exact ⟨0,fun d _ => clear_works a (by omega) hr ⟨by omega,lt,no⟩⟩

end SesameDown.Window
#print axioms SesameDown.Window.gap_after
#print axioms SesameDown.Window.stable_iff
