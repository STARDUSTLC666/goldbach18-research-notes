import DriftExtend59
/-! The eleven fixed rows bound the non-self one-transitions.
The remaining seven rows are wholly unrestricted. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Goldbach18.Drift59
open Port56 Seed55 Cross49 Strip58
variable {g : Plug} {n q D : ℕ}


/-- A single correctly handled larger composite forbids a clean
eleven-cell interval apart from the final-head exception. -/
theorem required {w : ℕ → A 18} (pr : Progress g) (hq : 2 ≤ q)
    (many : Compatible (board g) D)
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
  have newer := Compatible.extend (Probe.capacity g) (show l+↑(10:ℕ) ≤ l+10 by omega)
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

def Marked (g : Plug) (q : ℕ) : Prop :=
  grows g 2 q ∧
    ∀ n w, Trace (board g) 14 2 q (2+q) 2 n w →
      ∀ l : ℤ, 4 ≤ l → l+10 ≤ (q:ℤ)+4 → (w n).p ≠ l →
        ∃ i, i < n ∧ l ≤ (w i).p ∧ (w i).p ≤ l+10 ∧ erase w i

theorem marked (pr : Progress g) (hq : q.Prime)
    (many : Compatible (board g) D) (bad : ¬(q+D).Prime)
    (first : RightAtTwo g q) (later : RightAtTwo g (q+D)) : Marked g q :=
  ⟨first.1 hq,fun _ _ tr => required pr hq.two_le many bad later tr⟩

theorem Marked.count (h : Marked g q) :
    Writes (board g) 14 2 q (2+q) 2 (q/11) := by
  refine ⟨h.1,?_⟩
  intro n f tr
  apply packWindows
  intro l lo hi ne
  obtain ⟨i,e,u,v,t⟩ := h.2 n f tr l (by omega) (by omega) ne
  exact ⟨i,e,u,by omega,t⟩

theorem Marked.twelve {w : ℕ → A 18} (h : Marked g q)
    (tr : Trace (board g) 14 2 q (2+q) 2 n w)
    (l : ℤ) (lo : 4 ≤ l) (hi : l+11 ≤ (q:ℤ)+4) :
    ∃ i, i < n ∧ l ≤ (w i).p ∧ (w i).p ≤ l+11 ∧ erase w i := by
  by_cases eq : (w n).p = l
  · obtain ⟨i,e,u,v,t⟩ := h.2 n w tr (l+1) (by omega) (by omega) (by omega)
    exact ⟨i,e,by omega,by omega,t⟩
  obtain ⟨i,e,u,v,t⟩ := h.2 n w tr l lo (by omega) eq
  exact ⟨i,e,u,by omega,t⟩

end Goldbach18.Drift59
#print axioms Goldbach18.Drift59.marked
#print axioms Goldbach18.Drift59.Marked.count
#print axioms Goldbach18.Drift59.Marked.twelve
