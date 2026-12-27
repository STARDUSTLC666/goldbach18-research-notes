import ReturnTrial
import Control
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace New18.Room.NoPort
open Motion
variable {x : Conf}

lemma before_one (l : Tape) : (∃ d, l=z d) ∨ ∃ d t, l=z d ++ true::t := by
  induction l with
  | nil => exact .inl ⟨0,rfl⟩
  | cons b l ih =>
    cases b
    · rcases ih with ⟨d,rfl⟩|⟨d,t,rfl⟩
      · exact .inl ⟨d+1,rfl⟩
      exact .inr ⟨d+1,t,rfl⟩
    exact .inr ⟨0,l,rfl⟩

lemma before_zero (l : Tape) : ∃ d t, norm l=norm (w d ++ false::t) := by
  induction l with
  | nil => exact ⟨0,[],rfl⟩
  | cons b l ih =>
    cases b
    · exact ⟨0,l,rfl⟩
    obtain ⟨d,t,h⟩ := ih
    exact ⟨d+1,t,congrArg (push true) h⟩

lemma replace_L {l u r v : Tape} {s : State} (a : norm l=norm u) (b : norm r=norm v) :
    L s l r = L s u v := by
  rw [L,L,←nt,←nt,←nh l,←nh u,a,b]

lemma extend_norm (l : Tape) {u v : Tape} (a : norm u=norm v) :
    norm (l++u)=norm (l++v) := by
  induction l with
  | nil => exact a
  | cons b l ih => exact congrArg (push b) ih


theorem Away.noMzero (a : Away x) (can : Canonical x) (st : x.s=.M) (e : x.h=false) : False := by
  have ex : x=L .M (false::x.l) x.r := by
    simp only [L,List.tail_cons,List.headD_cons,can.1,can.2,←e,←st]
  have p : Away (L .M (false::x.l) x.r) := by rw [←ex];exact a
  have y := p.next ((M0 x.l x.r).go (by intro v;cases v))
  rcases before_one x.l with ⟨b,bh⟩|⟨b,l,bh⟩
  · rw [bh,show z b=z b++[] by simp] at y
    exact no_left (y.next ((Gs _ _ _).go (by intro v;cases v))) rfl
  rw [bh] at y
  have g := y.next (((Gs _ _ _).next (G1 _ _)).go (by intro v;cases v))
  rcases before_one l with ⟨s,rfl⟩|⟨s,u,rfl⟩
  · rw [show z s=z s++[] by simp] at g
    exact no_left (g.next ((Hs _ _ _).go (by intro v;cases v))) rfl
  have h := g.next (((Hs _ _ _).next (H1 _ _)).go (by intro v;cases v))
  obtain ⟨i,l',el⟩ := before_zero u
  obtain ⟨j,r',er⟩ := before_zero x.r
  have eg : L .I u (false::(z s++true::(z b++true::x.r)))=inner l' r' i (s+1) j b := by
    unfold inner
    apply replace_L el
    have v := extend_norm (false::(z s++true::(z b++[true]))) er
    simpa only [List.cons_append,List.nil_append,List.append_assoc,ws,zs] using v
  rw [eg] at h
  exact Away.inside _ _ _ _ _ _ (by omega) h
end New18.Room.NoPort
#print axioms New18.Room.NoPort.Away.noMzero
