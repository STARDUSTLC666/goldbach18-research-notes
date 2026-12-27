import MoveRuns
/-! Unidirectional returns of finite lists, without any normality assumption. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace New18.Room.Orbit31
open Motion
variable {c : Conf} {d : Bool} {p : ℕ}

def Glide (c : Conf) : Prop :=
  c.l=[] ∧ c.r=[] ∧ c.h=false ∧ (c.s=.B ∨ c.s=.L ∨ c.s=.N ∨ c.s=.G ∨ c.s=.H)

private def front (d : Bool) (c : Conf) : Tape := if d then c.r else c.l
private def back (d : Bool) (c : Conf) : Tape := if d then c.l else c.r

private lemma parts (h : goDir c=d) :
    front d (step c)=(front d c).tail ∧
    (step c).h=(front d c).headD false ∧
    back d (step c)=push (action c.s c.h).1 (back d c) := by
  unfold goDir at h
  cases d <;> simp [step,front,back,h]

private lemma pushing (b : Bool) (t : Tape) : t.length ≤ (push b t).length := by
  cases b <;> cases t <;> simp [push]

private lemma lengths (mono : ∀ i, goDir (run step c i)=d) (n : ℕ) :
    (front d (run step c n)).length ≤ (front d c).length ∧
    (back d c).length ≤ (back d (run step c n)).length := by
  induction n with
  | zero => exact ⟨le_rfl,le_rfl⟩
  | succ n ih =>
    obtain ⟨a,_,b⟩ := parts (mono n)
    rw [run,a,b]
    exact ⟨le_trans (by simp) ih.1,ih.2.trans (pushing _ _)⟩

private lemma bare (hp : 0<p) (h : run step c p=c) (mono : ∀ i, goDir (run step c i)=d) :
    c.l=[] ∧ c.r=[] ∧ (step c).h=false := by
  have shift (i : ℕ) : run step (step c) i=run step c (1+i) :=
    (run_add step c 1 i).symm
  have v := lengths (c:=step c) (d:=d) (fun i => by rw [shift];exact mono (1+i)) (p-1)
  rw [shift,show 1+(p-1)=p by omega,h] at v
  obtain ⟨a,r,b⟩ := parts (show goDir c=d from mono 0)
  rw [a,b] at v
  have f : front d c=[] := by
    have g := v.1
    rw [List.length_tail] at g
    exact List.length_eq_zero_iff.mp (by omega)
  have z : back d c=[] := by
    have g := v.2
    cases e : back d c with
    | nil => rfl
    | cons x t =>
      rw [e] at g
      cases hw : (action c.s c.h).1 <;> simp [push,hw] at g
  rw [r,f]
  cases d
  · exact ⟨f,z,rfl⟩
  exact ⟨z,f,rfl⟩

private lemma four (s : State) :
    (run step ⟨s,[],false,[]⟩ 4).l=[] →
    (run step ⟨s,[],false,[]⟩ 4).r=[] →
    (run step ⟨s,[],false,[]⟩ 4).h=false →
    (s=.B ∨ s=.L ∨ s=.N ∨ s=.G ∨ s=.H) := by
  cases s <;> decide +kernel

theorem glide (hp : 0<p) (h : run step c p=c)
    (mono : ∃ d, ∀ i, goDir (run step c i)=d) : Glide c := by
  obtain ⟨d,s⟩ := mono
  have all (t : ℕ) :
      (run step c t).l=[] ∧ (run step c t).r=[] ∧ (step (run step c t)).h=false := by
    refine bare hp ?_ (d:=d) (fun i => by rw [←run_add];exact s _)
    rw [←run_add,Nat.add_comm t,run_add,h]
  obtain ⟨l,r,_⟩ := all 0
  have b := (all (p-1)).2.2
  change (run step c (p-1+1)).h=false at b
  rw [show p-1+1=p by omega,h] at b
  refine ⟨l,r,b,?_⟩
  have e : c=⟨c.s,[],false,[]⟩ := by
    change c.l=[] at l
    change c.r=[] at r
    calc
      c = ⟨c.s,c.l,c.h,c.r⟩ := rfl
      _ = _ := by rw [l,r,b]
  apply four
  · rw [←e];exact (all 4).1
  · rw [←e];exact (all 4).2.1
  rw [←e];exact (all 3).2.2

theorem Glide.fixed (h : Glide c) : step c=c := by
  rcases c with ⟨s,l,b,r⟩
  change l=[] ∧ r=[] ∧ b=false ∧ _ at h
  obtain ⟨rfl,rfl,rfl,s'⟩ := h
  change s=.B ∨ s=.L ∨ s=.N ∨ s=.G ∨ s=.H at s'
  rcases s' with rfl|rfl|rfl|rfl|rfl <;> rfl

theorem Glide.run_eq (h : Glide c) (n : ℕ) : run step c n=c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run,ih,h.fixed]

theorem glide_iff : Glide c ↔ step c=c := by
  refine ⟨Glide.fixed,fun h => glide (p:=1) (by decide) h ⟨goDir c,?_⟩⟩
  intro i
  suffices run step c i = c by rw [this]
  induction i with
  | zero => rfl
  | succ i ih => rw [run,ih,h]

end New18.Room.Orbit31
#print axioms New18.Room.Orbit31.glide
#print axioms New18.Room.Orbit31.Glide.fixed
#print axioms New18.Room.Orbit31.Glide.run_eq
#print axioms New18.Room.Orbit31.glide_iff
