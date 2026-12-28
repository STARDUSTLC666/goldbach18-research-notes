import DirectedStretch58
/-! The eleven fixed rows bound the non-self one-transitions.
The remaining seven rows are wholly unrestricted. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Goldbach18.Strip58.Probe
open Port56 Seed55 Cross49
variable {g : Plug} {n q D : ℕ}

def allowed (d : Bool) : Finset (Fin 18) :=
  if d then {1,6,7,8,10,11,12,13,14,17} else {0,6,7,8,10,11,12,13,15}

theorem capacity (g : Plug) : Room (board g) 10 := by
  intro d
  refine ⟨allowed d,by cases d <;> decide,?_⟩
  intro s t h e
  cases d <;> fin_cases s <;>
    first | decide | (solve | simp [act,board] at h) | (simp [act,board] at h; exact (e h).elim)

theorem shorter (d : ℕ) (lo : 0 < d) (hi : d ≤ max 10 1) : d ∣ 2520 := by
  change d ≤ 10 at hi
  interval_cases d <;> decide

/-- A single correctly handled larger composite forbids a clean
eleven-cell interval apart from the final-head exception. -/
theorem required {w : ℕ → A 18} (pr : Progress g) (hq : 2 ≤ q)
    (many : ∀ d : ℕ, 0 < d → d ≤ max 10 1 → d ∣ D)
    (bad : ¬(q+D).Prime) (later : RightAtTwo g (q+D))
    (tr : Trace (board g) 14 2 q (2+q) 2 n w)
    (l : ℤ) (lo : 4 ≤ l) (hi : l+10 ≤ (q:ℤ)+4) (ne : (w n).p ≠ l) :
    ∃ i, i < n ∧ l ≤ (w i).p ∧ (w i).p ≤ l+10 ∧ erase w i := by
  by_contra! loss
  have clean : Solid l (l+10) (w 0).tape := by
    intro j u v
    rw [contents tr.src,tr.start,decide_eq_true_eq]
    omega
  have dry := still tr.path clean loss
  have a := dry.last l le_rfl (by omega)
  have b := dry.last (l+10) (by omega) le_rfl
  rw [contents tr.dst,decide_eq_true_eq] at a b
  have noGap : ¬(l ≤ (w n).p+q+3 ∧ (w n).p+q+3 ≤ l+10) := by
    intro s
    have z := dry.last _ s.1 s.2
    rw [contents tr.dst,decide_eq_true_eq] at z
    omega
  have newer := (capacity g).extend (show l+↑(10:ℕ) ≤ l+10 by omega)
    many dry (Or.inl (by rw [tr.start];omega)) (Or.inl (by omega))
  rw [backPair tr.src (by rw [tr.start];omega) (by rw [tr.start];omega),
      frontPair tr.dst (by omega) (by omega)] at newer
  obtain ⟨e,t⟩ := newer
  have pos : 0 < e := by
    by_contra! z
    rw [show e=0 by omega] at t
    have x := congrFun (congrArg Prod.snd (Option.some.inj t)) 3
    simp only [pair,decide_eq_decide] at x
    omega
  rw [Nat.add_assoc] at t
  exact pr.exclusive (q:=q+D) (by omega) ⟨⟨e,pos,t⟩,later.2 bad⟩

end Goldbach18.Strip58.Probe
#print axioms Goldbach18.Strip58.Probe.capacity
#print axioms Goldbach18.Strip58.Probe.required
