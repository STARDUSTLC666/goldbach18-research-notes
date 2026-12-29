import Observe
/-! A two-step interface for the wrap at the end of a residue count.
Adapted from dukedomlyx with OpenAI Codex, TmGoldbach17BlankSearch,
commit 18907f35d5d7f9b31c3ae4941987166c03a012dc. See NOTICE.
The existing definitions of the tape, canonical configurations and Hit
are shared. Only the wrap in the counter changes. -/
set_option autoImplicit false
namespace TM16.Bridge
open ZeroStart
variable {q : Labels S} {c : Code}

structure Rotor (q : Labels S) (c : Code) : Prop where
  count : InstrOK q.i c.x (c.z,true,q.l)
  leave : InstrOK q.i (!c.x) (!c.x,true,q.a)
  initialRun : InstrOK q.l c.r (!c.z,true,q.l)
  middle : InstrOK q.l (!c.r) (c.w,true,q.f)
  advance : InstrOK q.f c.v (!c.w,true,q.f)
  turn : InstrOK q.f (!c.v) (c.u,false,q.m)
  wrap : ∃ y, (∀ l r, Path watch ⟨q.m,l,c.w::c.u::r⟩ ⟨y,c.w::l,c.u::r⟩) ∧
    InstrOK y c.u (!c.w,true,q.b)
  reenter : InstrOK q.m (!c.w) (!c.v,false,q.g)
  erase : InstrOK q.b c.u (!c.w,true,q.b)
  beginTrial : InstrOK q.b (!c.u) (!c.u,false,q.entry)
  first : InstrOK q.entry (!c.w) (!c.v,false,q.g)
  restoreR : InstrOK q.g (!c.w) (c.v,false,q.g)
  divide : InstrOK q.g c.w (!c.r,false,q.h)
  restoreL : InstrOK q.h (!c.z) (c.r,false,q.h)
  again : InstrOK q.h c.z (c.r,false,q.i)
  finishL : InstrOK q.a c.r (c.x,true,q.a)
  see : InstrOK q.a (!c.r) (c.z,true,q.k)
  enterNext : InstrOK q.k c.v (c.w,true,q.n)
  clear : InstrOK q.n c.v (!c.w,true,q.n)
  last : InstrOK q.n (!c.v) (!c.w,true,q.b)

theorem rebuild (h : Rotor q c) (a b s t : Nat) (l r : Bits) :
    Path watch (swept q c a b s t l r) (ringPos q c a b (s+1) t l r) := by
  unfold swept ringPos
  rw [pad_s c.r]
  apply (goBack h.restoreR b _ _).trans
  apply (goLeft h.divide _ _).trans
  apply (goBack h.restoreL s _ _).trans
  exact goLeft h.again _ _

theorem launch (h : Rotor q c) (e t : Nat) (l r : Bits) :
    Path watch (trial q c e t l r) (ringPos q c 0 e 1 t l r) := by
  unfold trial
  rw [pad_s]
  apply (goLeft h.beginTrial _ _).trans
  apply (goLeft h.first _ _).trans
  exact rebuild h 0 e 0 t l r

theorem depart (h : Rotor q c) (a b s t : Nat) (l r : Bits) :
    Path watch (ringPos q c a b s (t+1) l r) (forward q c a b s t l r) := by
  unfold ringPos ZeroStart.guard
  rw [pad_s c.x]
  apply (goRight h.count _ _).trans
  apply (goAcross h.initialRun s _ _).trans
  exact goRight h.middle _ _

theorem rotateStep (h : Rotor q c) (a b s t : Nat) (l r : Bits) :
    Path watch (ringPos q c a (b+1) s (t+1) l r)
      (ringPos q c (a+1) b (s+1) t l r) := by
  apply (depart h _ _ _ _ _ _).trans
  unfold forward
  apply (goAcross h.advance (b+1) _ _).trans
  rw [pad_s (!c.w)]
  apply (goLeft h.turn _ _).trans
  apply (goLeft h.reenter _ _).trans
  have v := rebuild h (a+1) b s t l r
  unfold swept trail at v
  rw [pad_s c.u] at v
  exact v

theorem rotateReset (h : Rotor q c) (a s t : Nat) (l r : Bits) :
    Path watch (ringPos q c a 0 s (t+1) l r)
      (ringPos q c 0 a (s+1) t l r) := by
  apply (depart h _ _ _ _ _ _).trans
  unfold forward
  apply (goLeft h.turn _ _).trans
  obtain ⟨y,turn,finish⟩ := h.wrap
  apply (turn _ _).trans
  apply (goRight finish _ _).trans
  have scan := goAcross h.erase a ((!c.w)::c.w :: pad (!c.z) s (c.z :: ZeroStart.guard c t l)) ((!c.u)::r)
  rw [pad_append] at scan
  apply scan.trans
  apply (goLeft h.beginTrial _ _).trans
  apply (goLeft h.first _ _).trans
  exact rebuild h 0 a s t l r

theorem orbit (h : Rotor q c) (e j t : Nat) (l r : Bits) :
    Path watch (ringPos q c 0 e 1 (t+j) l r)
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

theorem testRemainder (h : Rotor q c) (e t : Nat) (l r : Bits) :
    Path watch (trial q c e t l r)
      (ringPos q c (t % (e+1)) (e-t % (e+1)) (t+1) 0 l r) := by
  have path := orbit h e t 0 l r
  rw [Nat.zero_add] at path
  exact (launch h _ _ _ _).trans path

theorem readResult (h : Rotor q c) (a b s : Nat) (l r : Bits) :
    Path watch (ringPos q c a b s 0 l r) (atK q c a b s l r) := by
  unfold ringPos
  apply (goRight h.leave _ _).trans
  apply (goAcross h.finishL s _ _).trans
  exact goRight h.see _ _

theorem reduceBound (h : Rotor q c) (a b s : Nat) (l r : Bits) :
    Path watch (atK q c a (b+1) s l r) (trial q c (a+b) s l r) := by
  unfold atK
  rw [pad_s]
  apply (goRight h.enterNext _ _).trans
  apply (goAcross h.clear b _ _).trans
  apply (goRight h.last _ _).trans
  have v := goAcross h.erase a ((!c.w)::pad (!c.w) b (c.w::c.z::ZeroStart.guard c s l)) ((!c.u)::r)
  rw [← pad_s, pad_merge,←Nat.add_assoc] at v
  exact v

theorem maxFactor (h : Rotor q c) (n e t : Nat) (l r : Bits) (size : n=e+t+2)
    (skip : ∀ d, e+1 < d → d < n → ¬ d ∣ n) :
    ∃ a s, Hit n (a+1) ∧ s+a+1=n ∧ Path watch (trial q c e t l r) (atK q c a 0 s l r) := by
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

theorem fullTrial (h : Rotor q c) (n e t : Nat) (l r : Bits) (size : n=e+t+2)
    (aboveHalf : n ≤ 2*(e+1)+1) :
    ∃ a s, Hit n (a+1) ∧ s+a+1=n ∧ Path watch (trial q c e t l r) (atK q c a 0 s l r) := by
  apply maxFactor h _ _ _ _ _ size
  intro d lo hi hd
  have below := Nat.le_of_dvd (show 0 < n-d by omega) (Nat.dvd_sub hd (Nat.dvd_refl d))
  omega

end TM16.Bridge
#print axioms TM16.Bridge.fullTrial
