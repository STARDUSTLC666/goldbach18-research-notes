import TailDefs56
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Goldbach18.Port56Tail
open Port56
variable {f : Plug} {p q a b t i j : ℕ} {P : ℕ → Prop}

/-- Uniform passage through total 14 from the blank input. -/
theorem to14 (h : Test f P) (inc : ∀ n, F n → P n) :
    reaches (board f) (blank 5) (pair 14 14 2) := by
  have w (p a : ℕ) (lo : 2≤a) (hi : a≤p) (x : F a) (y : F (p+2-a)) :
      grows f p 2 := h.find p 2 a (by omega) le_rfl lo hi (inc _ x) (inc _ y)
  have a := (h.boot (inc _ (.inl rfl))).trans
    (w 2 2 (by decide) (by decide) (by unfold F;omega) (by unfold F;omega))
  have b := a.trans (w 4 3 (by decide) (by decide) (by unfold F;omega) (by unfold F;omega))
  have c := b.trans (w 6 3 (by decide) (by decide) (by unfold F;omega) (by unfold F;omega))
  have d := c.trans (w 8 5 (by decide) (by decide) (by unfold F;omega) (by unfold F;omega))
  have e := d.trans (w 10 5 (by decide) (by decide) (by unfold F;omega) (by unfold F;omega))
  exact e.trans (w 12 7 (by decide) (by decide) (by unfold F;omega) (by unfold F;omega))

theorem end_row (h : Test f P) (hp : 1≤p) (hq : 2≤q)
    (block : ∀ a b, 2≤a → 2≤b → a+b=p+q → P a → ¬P b) :
    reaches (board f) (pair 14 p q) (output 17 (p+q)) := by
  induction p generalizing q with
  | zero => omega
  | succ p ih =>
    by_cases e : p=0
    · subst p
      rw [show 0+1+q=q+1 by omega]
      exact ⟨6,by decide,unit f q⟩
    have z := (h.updates (p+1) q (by omega) hq).2
      (fun g => block _ _ (by omega) hq rfl g.1 g.2)
    rw [show p+1+q=p+(q+1) by omega] at block ⊢
    exact z.trans (ih (by omega) (by omega) block)

/-- Only values up to 14 matter for the final row. -/
theorem blocked16 (h : Test f P) (inc : ∀ n, F n → P n)
    (lim : ∀ n, 2≤n → n≤14 → P n → A n) :
    reaches (board f) (blank 5) (output 17 16) := by
  apply (to14 h inc).trans
  apply end_row (p:=14) (q:=2) h (by decide) le_rfl
  intro a b l r u x y
  have c := lim a l (by omega) x
  have d := lim b r (by omega) y
  unfold A at c d
  omega

theorem terminal_A (h : Test f A) :
    reaches (board f) (blank 5) (output 17 16) :=
  blocked16 h (fun _ => F_A) (fun _ _ _ => id)

theorem terminal_F (h : Test f F) :
    reaches (board f) (blank 5) (output 17 16) :=
  blocked16 h (fun _ => id) (fun _ _ _ => F_A)

end Goldbach18.Port56Tail
#print axioms Goldbach18.Port56Tail.to14
#print axioms Goldbach18.Port56Tail.end_row
#print axioms Goldbach18.Port56Tail.blocked16
#print axioms Goldbach18.Port56Tail.terminal_A
#print axioms Goldbach18.Port56Tail.terminal_F
