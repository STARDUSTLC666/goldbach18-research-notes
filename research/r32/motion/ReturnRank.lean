import ReturnZero
/- A decreasing rank for the residual state graph. Equal-rank
edges must all move in a direction fixed by the component. -/
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace New18.Room.NoPort
open Motion
variable {x y : Conf}

def level : State → ℕ
  | .O | .F => 0
  | .M | .N | .D | .Q => 1
  | .K | .B | .J => 2
  | .A | .L | .E => 3
  | .I | .R => 4
  | .H | .P => 5
  | .G | .C => 6

def pole : State → Bool
  | .G | .H | .E | .P | .Q | .R | .D => false
  | _ => true

theorem ranks (s : State) : ∀ v : Bool, s≠.O → ¬(s=.M ∧ v=false) → ¬(s=.F ∧ v=false) →
    level (action s v).2.2 ≤ level s ∧
    (level (action s v).2.2 = level s →
       (action s v).2.1 = pole s ∧ pole (action s v).2.2=pole s) := by
  cases s <;> decide +kernel

lemma pendulum (s : x.s=.F) (b : x.h=false) (v : (step x).h=true) :
    swings (readout x) := by
  rw [← hit_iff,←readout_step]
  change hit x.s x.h (step x).h=true
  rw [s,b,v]
  rfl

lemma canon (a : Canonical x) (g : Go x y) : Canonical y := by
  obtain ⟨i,rfl⟩ := g
  induction i with
  | zero => exact a
  | succ i ih => exact canonical_step ih

lemma eligible (a : Away x) (c : Canonical x) (ns : ¬swings (readout x)) :
    level (step x).s ≤ level x.s ∧
      (level (step x).s=level x.s → goDir x=pole x.s ∧ pole (step x).s=pole x.s) := by
  have f : ¬(x.s=.F ∧ x.h=false) := by
    rintro ⟨s,b⟩
    cases e : (step x).h
    · exact (a.next (walk x)).noMzero (canonical_step c) (by simp [step,s,b,action]) e
    exact ns (pendulum s b e)
  have h : (step x).s=(action x.s x.h).2.2 := by
    unfold step
    cases action x.s x.h with
    | mk w d => cases d with
      | mk d t => cases d <;> rfl
  rw [h]
  exact ranks _ _ (a.avoids _ (stay _)) (fun h => a.noMzero c h.1 h.2) f

theorem Away.leads (a : Away x) (c : Canonical x) :
    ∃ y, Go x y ∧ swings (readout y) := by
  classical
  by_contra! no
  have b : ∃ n, ∃ y, Go x y ∧ level y.s=n := ⟨_,x,stay x,rfl⟩
  obtain ⟨u,g,k⟩ := Nat.find_spec b
  have d (i : ℕ) : Go x (run step u i) := chain g ⟨i,rfl⟩
  have f (i : ℕ) := eligible (a.next (d i)) (canon c (d i)) (no _ (d i))
  have v (i : ℕ) : level (run step u i).s=Nat.find b ∧ pole (run step u i).s=pole u.s := by
    induction i with
    | zero => exact ⟨k,rfl⟩
    | succ i ih =>
      have l := Nat.find_min' b ⟨_,d (i+1),rfl⟩
      have t : level (step (run step u i)).s=Nat.find b :=
        le_antisymm ((f i).1.trans ih.1.le) l
      exact ⟨t,((f i).2 (t.trans ih.1.symm)).2.trans ih.2⟩
  obtain ⟨i,z⟩ := a.both u g (pole u.s)
  exact z (((f i).2 ((v (i+1)).1.trans (v i).1.symm)).1.trans (v i).2)
end New18.Room.NoPort
#print axioms New18.Room.NoPort.ranks
#print axioms New18.Room.NoPort.Away.leads
