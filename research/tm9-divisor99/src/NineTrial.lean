import NineSpec
/-! Delayed-return version of the modular trial argument in
dukedomlyx and OpenAI Codex, commit 18907f35, following R98 Rotor. -/
set_option autoImplicit false
namespace TM16.Nine
open ZeroStart
variable {σ : Type} {P : Rules σ} {q : Labels σ} {c : Code}
theorem rebuild (h : Counter P q c) (a b s t : Nat) (l r : Bits) :
    Path (tick P) (swept q c a b s t l r) (ringPos q c a b (s+1) t l r) := by
  unfold swept ringPos
  rw [pad_s c.r]
  apply (back h.restoreR b _ _).trans
  apply (left1 h.divide _ _).trans
  apply (back h.restoreL s _ _).trans
  exact left1 h.again _ _

theorem launch (h : Counter P q c) (e t : Nat) (l r : Bits) :
    Path (tick P) (trial q c e t l r) (ringPos q c 0 e 1 t l r) := by
  unfold trial
  rw [pad_s]
  apply (left1 h.beginTrial _ _).trans
  apply (left1 h.first _ _).trans
  exact rebuild h 0 e 0 t l r

theorem depart (h : Counter P q c) (a b s t : Nat) (l r : Bits) :
    Path (tick P) (ringPos q c a b s (t+1) l r) (forward q c a b s t l r) := by
  unfold ringPos ZeroStart.guard
  rw [pad_s c.x]
  apply (right1 h.count _ _).trans
  apply (across h.initialRun s _ _).trans
  exact right1 h.middle _ _

theorem rotateStep (h : Counter P q c) (a b s t : Nat) (l r : Bits) :
    Path (tick P) (ringPos q c a (b+1) s (t+1) l r)
      (ringPos q c (a+1) b (s+1) t l r) := by
  apply (depart h _ _ _ _ _ _).trans
  unfold forward
  apply (across h.advance (b+1) _ _).trans
  rw [pad_s (!c.w)]
  apply (left1 h.turn _ _).trans
  apply (left1 h.reenter _ _).trans
  have v := rebuild h (a+1) b s t l r
  unfold swept trail at v
  rw [pad_s c.u] at v
  exact v

theorem rotateReset (h : Counter P q c) (a s t : Nat) (l r : Bits) :
    Path (tick P) (ringPos q c a 0 s (t+1) l r)
      (ringPos q c 0 a (s+1) t l r) := by
  apply (depart h _ _ _ _ _ _).trans
  unfold forward
  apply (left1 h.turn _ _).trans
  obtain ⟨y,turn,finish⟩ := h.wrap
  apply (right1 turn _ _).trans
  apply (right1 finish _ _).trans
  have scan := across h.erase a ((!c.w)::c.w :: pad (!c.z) s (c.z :: ZeroStart.guard c t l)) ((!c.u)::r)
  rw [pad_append] at scan
  apply scan.trans
  apply (left1 h.beginTrial _ _).trans
  apply (left1 h.first _ _).trans
  exact rebuild h 0 a s t l r

theorem orbit (h : Counter P q c) (e j t : Nat) (l r : Bits) :
    Path (tick P) (ringPos q c 0 e 1 (t+j) l r)
      (ringPos q c (j % (e+1)) (e-j % (e+1)) (j+1) t l r) := by
  induction j generalizing t with
  | zero => simp; exact ZeroStart.Path.refl _ _
  | succ j ih =>
    rw [show t+(j+1) = t+1+j by omega]
    apply (ih (t+1)).trans
    have sm := Nat.mod_lt j (show 0 < e+1 by omega)
    rw [← Nat.mod_add_mod j (e+1) 1]
    by_cases a : j % (e+1) = e
    · rw [a,Nat.sub_self,Nat.mod_self,Nat.sub_zero]
      exact rotateReset h _ _ _ _ _
    rw [Nat.mod_eq_of_lt (show j % (e+1)+1 < e+1 by omega),
        show e-j % (e+1)=e-(j % (e+1)+1)+1 by omega]
    exact rotateStep h _ _ _ _ _ _

theorem testRemainder (h : Counter P q c) (e t : Nat) (l r : Bits) :
    Path (tick P) (trial q c e t l r)
      (ringPos q c (t % (e+1)) (e-t % (e+1)) (t+1) 0 l r) := by
  have path := orbit h e t 0 l r
  rw [Nat.zero_add] at path
  exact (launch h _ _ _ _).trans path

theorem readResult (h : Counter P q c) (a b s : Nat) (l r : Bits) :
    Path (tick P) (ringPos q c a b s 0 l r) (atK q c a b s l r) := by
  unfold ringPos
  apply (right1 h.leave _ _).trans
  apply (across h.finishL s _ _).trans
  exact right1 h.see _ _

theorem reduceBound (h : Counter P q c) (a b s : Nat) (l r : Bits) :
    Path (tick P) (atK q c a (b+1) s l r) (trial q c (a+b) s l r) := by
  unfold atK
  rw [pad_s]
  apply (right1 h.enterNext _ _).trans
  apply (across h.clear b _ _).trans
  apply (right1 h.last _ _).trans
  have v := across h.erase a ((!c.w)::pad (!c.w) b (c.w::c.z::ZeroStart.guard c s l)) ((!c.u)::r)
  rw [← pad_s, pad_merge,←Nat.add_assoc] at v
  exact v

theorem maxFactor (h : Counter P q c) (n e t : Nat) (l r : Bits) (size : n=e+t+2)
    (skip : ∀ d, e+1 < d → d < n → ¬ d ∣ n) :
    ∃ a s, Hit n (a+1) ∧ s+a+1=n ∧ Path (tick P) (trial q c e t l r) (atK q c a 0 s l r) := by
  induction e generalizing t with
  | zero =>
    have path := testRemainder h 0 t l r
    rw [show t % (0+1)=0 from Nat.mod_one _] at path
    exact ⟨0,t+1,⟨by omega, by omega, Nat.one_dvd n,skip⟩,by omega,
      path.trans (readResult h 0 0 (t+1) _ _)⟩
  | succ e ih =>
    have path := testRemainder h (e+1) t l r
    by_cases yes : t % (e+1+1) = e+1
    · have dv := (remainder_iff _ _).mp yes
      rw [yes,Nat.sub_self] at path
      exact ⟨e+1,t+1,⟨by omega,by omega,size.symm ▸ dv,skip⟩, by omega,
        path.trans (readResult h _ _ _ _ _)⟩
    have ne : ∀ d, e+1 < d → d < n → ¬ d ∣ n := by
      intro d lo hi
      by_cases hd : d = e+1+1
      · rw [hd,size,←remainder_iff]
        exact yes
      exact skip d (by omega) hi
    have less := Nat.mod_lt t (show 0 < e+1+1 by omega)
    have down := reduceBound h (t % (e+1+1)) (e-t % (e+1+1)) (t+1) l r
    rw [show t % (e+1+1)+(e-t % (e+1+1))=e by omega] at down
    rw [show e+1-t % (e+1+1)=e-t % (e+1+1)+1 by omega] at path
    obtain ⟨a,s,hit,sz,go⟩ := ih (t+1) (by omega) ne
    exact ⟨a,s,hit,sz,path.trans ((readResult h _ _ _ _ _).trans (down.trans go))⟩

theorem fullTrial (h : Counter P q c) (n e t : Nat) (l r : Bits) (size : n=e+t+2)
    (aboveHalf : n ≤ 2*(e+1)+1) :
    ∃ a s, Hit n (a+1) ∧ s+a+1=n ∧ Path (tick P) (trial q c e t l r) (atK q c a 0 s l r) := by
  apply maxFactor h _ _ _ _ _ size
  intro d lo hi hd
  have below := Nat.le_of_dvd (show 0 < n-d by omega) (Nat.dvd_sub hd (Nat.dvd_refl d))
  omega


end TM16.Nine
#print axioms TM16.Nine.fullTrial
