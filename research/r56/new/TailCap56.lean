import TailStop56
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Goldbach18.Port56Tail
open Port56
variable {f : Plug} {p q a b t i j : ℕ} {P : ℕ → Prop}

def possible (P : ℕ→Prop) (p q : ℕ) : Prop :=
  ∃ a, 2≤a ∧ a≤p ∧ P a ∧ P (p+q-a)

lemma accepts (h : Test f P) (hq : 2≤q) (y : possible P p q) : grows f p q := by
  obtain ⟨a,l,g,x,w⟩ := y
  exact h.find p q a (by omega) hq l g x w

lemma rejects (h : Test f P) (hp : 1≤p) (hq : 2≤q) (bad : ¬possible P p q) :
    reaches (board f) (pair 14 p q) (output 17 (p+q)) := by
  induction p generalizing q with
  | zero => omega
  | succ p ih =>
    by_cases e : p=0
    · subst p
      rw [show 0+1+q=q+1 by omega]
      exact ⟨6,by decide,unit f q⟩
    have z := (h.updates (p+1) q (by omega) hq).2 (fun g =>
      bad ⟨p+1,by omega,le_rfl,g.1,by rw [show p+1+q-(p+1)=q by omega];exact g.2⟩)
    rw [show p+1+q=p+(q+1) by omega]
    apply z.trans
    apply ih (by omega) (by omega)
    rintro ⟨a,l,u,x,y⟩
    exact bad ⟨a,l,by omega,x,by rw [show p+1+q=p+(q+1) by omega];exact y⟩

lemma barrier (h : Test f P) (hp : 1≤p) (hq : 2≤q) (w : ℕ)
    (bad : ∀ a b, a+b=p+q+2*w → P a → ¬P b) :
    ∃ l, l≤p+q+2*w ∧ reaches (board f) (pair 14 p q) (output 17 l) := by
  induction w generalizing p q with
  | zero => exact ⟨_,le_rfl,end_row h hp hq (fun a b _ _ => bad a b)⟩
  | succ w ih =>
    by_cases a : possible P p q
    · have e : p+q+2+2*w=p+q+2*(w+1) := by omega
      rw [←e] at bad ⊢
      obtain ⟨l,z,g⟩ := ih (p:=p+q) (q:=2) (by omega) le_rfl bad
      exact ⟨_,z,(accepts h hq a).trans g⟩
    exact ⟨_,by omega,rejects h hp hq a⟩

theorem cap_A (h : Test f A) (hp : 1≤p) (hq : 2≤q) :
    ∃ l, l≤ max 16 (p+q+8) ∧ reaches (board f) (pair 14 p q) (output 17 l) := by
  have plan : ∃ w, p+q+2*w≤ max 16 (p+q+8) ∧ (p+q+2*w)%5=1 ∧ 6<p+q+2*w := by
    by_cases s : 6<p+q
    · exact ⟨(3+2*(p+q))%5,by omega,by omega,by omega⟩
    by_cases e : (p+q)%2=0
    · exact ⟨(16-(p+q))/2,by omega,by omega,by omega⟩
    exact ⟨(11-(p+q))/2,by omega,by omega,by omega⟩
  obtain ⟨w,b,e,l⟩ := plan
  have y (a c : ℕ) (u : a+c=p+q+2*w) (t : A a) : ¬A c := by
    unfold A at *
    omega
  obtain ⟨n,a,g⟩ := barrier h hp hq w y
  exact ⟨_,a.trans b,g⟩

theorem cap_F (h : Test f F) (hp : 1≤p) (hq : 2≤q) :
    ∃ l, l≤ max 16 (p+q) ∧ reaches (board f) (pair 14 p q) (output 17 l) := by
  let w := (16-(p+q))/2
  have y (a c : ℕ) (u : a+c=p+q+2*w) (t : F a) : ¬F c := by
    unfold w at u
    unfold F at *
    omega
  obtain ⟨n,a,g⟩ := barrier h hp hq w y
  exact ⟨_,by unfold w at a;omega,g⟩

end Goldbach18.Port56Tail
#print axioms Goldbach18.Port56Tail.accepts
#print axioms Goldbach18.Port56Tail.rejects
#print axioms Goldbach18.Port56Tail.barrier
#print axioms Goldbach18.Port56Tail.cap_A
#print axioms Goldbach18.Port56Tail.cap_F
