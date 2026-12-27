import HeadTrials
/-! Every trial starts at offset n+1. It never crosses that offset
and reaches at worst -1 on the left. The block ends at its key. -/
set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 16000
namespace New18.Head
open Motion
open Tick (inside part scan key blockCost)

theorem inner_path (l r : Tape) (d u s a b : ℕ) (hd : a+b+1=d) :
    Box (inner l r u s a b) (inner l r 0 (u+s) ((a+u)%d) (d-1-(a+u)%d))
      (inside u s a b) (-(u:ℤ)) (-(u:ℤ)) (s+d+2:ℤ) := by
  induction u generalizing s a b with
  | zero =>
    rw [Nat.zero_add,Nat.add_zero,Nat.mod_eq_of_lt (by omega : a<d),show d-1-a=b by omega]
    exact (zero _).pad (by omega) (by intros;exact ⟨by omega,by omega⟩)
  | succ u ih =>
    rw [show u+1+s=u+(s+1) by omega]
    cases b with
    | zero =>
      rw [show a+(u+1)=u+d by omega,Nat.add_mod_right,inside]
      have rest := ih (s+1) 0 a (by omega)
      rw [Nat.zero_add] at rest
      have z := (wrapTrace l r u s a).next rest
      rw [show 1+(s+(1+(1+(1+(a+1+(1+(1+(a+(1+(s+1))))))))))=2*s+2*a+9 by omega] at z
      exact z.pad (by omega) (by intros;repeat' apply And.intro;all_goals omega)
    | succ b =>
      rw [show a+(u+1)=a+1+u by omega,inside]
      have z := (advance l r u s a b).next (ih (s+1) (a+1) b (by omega))
      rw [show 1+(s+(1+(b+1+(1+(1+(b+(1+(s+1))))))))=2*s+2*b+7 by omega] at z
      exact z.pad (by omega) (by intros;repeat' apply And.intro;all_goals omega)

theorem part_path (l r : Tape) (n t d : ℕ) (hd : 0<d) (e : t+d+1=n) :
    Box (trial l r t d)
      (if d ∣ n then finish l r (t+3) (d-1) else trial l r (t+1) (d-1)) (part n t d)
      (if d ∣ n then 1-(d:ℤ) else 0) (-n-2:ℤ) 0 := by
  have h := left (initialLeft l r t (d-1))
  rw [Nat.sub_add_cancel hd,show d-1+4=d+3 by omega] at h
  have g := inner_path l r d t 1 0 (d-1) (by omega)
  rw [Nat.zero_add] at g
  have w := h.next g
  have lt := Nat.mod_lt t hd
  unfold part
  by_cases v : d ∣ n
  · have hz := (counter_zero hd e).mpr v
    rw [hz,show t%d=d-1 by omega] at w
    rw [ite_eq_left v,ite_eq_left v,ite_eq_left v,show t+4=1+(t+1+(1+1)) by omega]
    exact (w.next (doneTrace l r t (d-1))).pad (by omega)
      (by intros;repeat' apply And.intro;all_goals omega)
  have hz := mt (counter_zero hd e).mp v
  obtain ⟨b,hb⟩ : ∃ b, d-1-t%d=b+1 := ⟨d-1-t%d-1,by omega⟩
  rw [hb] at w
  have j := w.next (failTrace l r t (t%d) b)
  rw [show t%d+(b+1)=d-1 by omega] at j
  rw [ite_eq_right v,ite_eq_right v,ite_eq_right v,
    show t+d+3=1+(t+1+(1+(1+(b+(1+t%d))))) by omega]
  exact j.pad (by omega) (by intros;repeat' apply And.intro;all_goals omega)

theorem scanned (l r : Tape) (n t d : ℕ) (hd : 0<d) (e : t+d+1=n) :
    ∃ f, 0<f ∧ f<n ∧ f ∣ n ∧ (∀ k, f<k → k<n → ¬ k ∣ n) ∧
    (scan n t d).1+f=n+2 ∧
    Box (trial l r t d) (finish l r (scan n t d).1 (f-1)) (scan n t d).2
      (1-f:ℤ) (-n-2:ℤ) 0 ∨
    ∃ g, d<g ∧ g<n ∧ g ∣ n := by
  induction d generalizing t with
  | zero => omega
  | succ d ih =>
    have h := part_path l r n t (d+1) hd e
    by_cases g : ∃ u, d+1<u ∧ u<n ∧ u ∣ n
    · exact ⟨0,.inr g⟩
    push Not at g
    by_cases v : d+1 ∣ n
    · simp only [scan,ite_eq_left v] at h ⊢
      exact ⟨d+1,.inl ⟨hd,by omega,v,g,by omega,h⟩⟩
    have h' : 0<d := by
      by_contra! no
      rw [show d=0 by omega] at v
      exact v (one_dvd n)
    obtain ⟨f,H|⟨a,b,c,w⟩⟩ := ih (t+1) h' (by omega)
    · obtain ⟨a,b,c,u,w,r⟩ := H
      simp only [scan,ite_eq_right v,Nat.add_sub_cancel] at h ⊢
      exact ⟨f,.inl ⟨a,b,c,u,w,(h.next r).pad (by omega)
        (by intros;repeat' apply And.intro;all_goals omega)⟩⟩
    by_cases x : a=d+1
    · exact False.elim (v (x ▸ w))
    exact False.elim (g a (by omega) c w)

theorem block (l r : Tape) (n : ℕ) (hn : 2≤n) :
    (n.Prime → Box (entry l r n) (finish l r (n+1) 0) (blockCost n)
      (n+1:ℤ) (-1) (n+1:ℤ)) ∧
    (¬n.Prime → ∃ b, key n+b=n ∧ Box (entry l r n) (finish l r (key n) (b+1))
      (blockCost n) (key n) (-1) (n+1:ℤ)) := by
  obtain ⟨d,H|⟨_,_,_,_⟩⟩ := scanned l r n 0 (n-1) (by omega) (by omega)
  · obtain ⟨a,b,c,v,e,h⟩ := H
    have g := (right (initialRight l r hn)).next h
    have u : Box (entry l r n) (finish l r (key n) (d-1))
        (blockCost n) (key n) (-1) (n+1:ℤ) := by
      unfold blockCost key
      rw [Nat.add_comm 1]
      exact g.pad (by omega) (by intros;repeat' apply And.intro;all_goals omega)
    change key n+d=n+2 at e
    constructor
    · intro pr
      have eq := (pr.eq_one_or_self_of_dvd d c).resolve_right (by omega)
      rw [show key n=n+1 by omega,eq] at u
      exact u.pad (by omega) (by intros;exact ⟨by omega,by omega⟩)
    intro np
    have l : 2≤d := by
      by_contra no
      exact np (Nat.prime_def_lt'.mpr ⟨hn,fun k hk hkn => v k (by omega) hkn⟩)
    exact ⟨d-2,by omega,by rw [show d-2+1=d-1 by omega];exact u⟩
  omega
end New18.Head
#print axioms New18.Head.inner_path
#print axioms New18.Head.block
