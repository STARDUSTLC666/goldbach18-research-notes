import PortRank
/-! The clock starts at the B delimiter of a standard trial. -/
set_option autoImplicit false
namespace TM16.Port
open ZeroStart TM16.Nine
variable {σ : Type} {P : Rules σ} {q : Labels σ} {c : Code}

def probe (q : Labels σ) (c : Code) (n : ℕ) (l r : Bits) :=
  trial q c (n-2) 0 l r

theorem nextTime {α : Type} (f : α → Option α) (x : α) (t : ℕ) :
    iter f x (t+1) = (iter f x t).bind f := rfl

theorem firstTime {α : Type} (f : α → Option α) (x : α) :
    iter f x 0 = some x := rfl

theorem two (h : Bare P q c) (l r : Bits) :
    iter (tick P) (probe q c 2 l r) 7 = some (atK q c 0 0 1 l r) := by
  simp only [nextTime,firstTime]
  simp [probe,trial,atK,ZeroStart.guard,trail,pad,tick,front,swing,h.beginTrial,h.first,h.divide,
    h.again,h.leave,h.finishL,h.see]

def wrapPoint (q : Labels σ) (c : Code) (l r : Bits) : Zipper σ :=
  ⟨q.m,(!c.z)::c.z::(!c.x)::l,c.w::c.u::(!c.u)::r⟩

theorem three (h : Bare P q c) (l r : Bits) :
    iter (tick P) (probe q c 3 l r) 18 = some (wrapPoint q c l r) := by
  simp only [nextTime,firstTime]
  simp [probe,trial,wrapPoint,ZeroStart.guard,pad,tick,front,swing,h.beginTrial,h.first,h.divide,
    h.again,h.leave,h.finishL,h.see,h.enterNext,h.last,h.restoreR,h.count,h.initialRun,
    h.middle,h.turn]

/-- The clocks are local to each trial. Neither exterior tape is constrained. -/
theorem minimum [Fintype σ] (h : Bare P q c) (a b d e l r : Bits)
    (ok2 : ¬ Stops (tick P) (probe q c 2 a b) 7)
    (ok3 : ¬ Stops (tick P) (probe q c 3 d e) 18)
    (n t : ℕ) (halt : Stops (tick P) (probe q c n l r) t) : 11 ≤ Fintype.card σ := by
  have out : P q.k (!c.v) ≠ none := by
    intro absent
    exact ok2 ⟨_,two h a b,by simp [tick,atK,pad,front,absent]⟩
  have wrap : P q.m c.w ≠ none := by
    intro absent
    exact ok3 ⟨_,three h d e,by simp [tick,wrapPoint,front,absent]⟩
  exact rank11 h wrap out .b _ _ (by rw [pad_s]; simp [Clean,front]) t halt

def Detects (P : Rules σ) (q : Labels σ) (c : Code) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ((∃ t, Stops (tick P) (probe q c n [] []) t) ↔ ¬ n.Prime)

theorem needs11 [Fintype σ] (h : Bare P q c) (ok : Detects P q c) :
    11 ≤ Fintype.card σ := by
  obtain ⟨t,ht⟩ := (ok 4 (by decide)).mpr (by decide)
  exact minimum h [] [] [] [] [] []
    (fun f => (ok 2 (by decide)).mp ⟨_,f⟩ (by decide))
    (fun f => (ok 3 (by decide)).mp ⟨_,f⟩ (by decide))
    4 t ht

end TM16.Port
#print axioms TM16.Port.minimum
#print axioms TM16.Port.needs11
