import Lanes107
/-! A single retargeting distinguishes solvable and unsolvable rows.
At an alarm Quick16 goes right, then left, returning to the same tape
and head. Six variants omit exactly those two actions. -/
set_option autoImplicit false
set_option maxHeartbeats 19000000
set_option maxRecDepth 16000
namespace Shape107
open QuickStream ZeroStart
def Before (t : ℕ) := ∀ i, i<t → ¬alarm (trace i)
theorem untilReport (v : V) (t : ℕ) (f : Before t) : aligns v (trace t) (atTime v t) := by
  induction t with
  | zero => exact initial v
  | succ t ih =>
    rw [trace_succ,time_succ]
    exact (next (ih fun i h => f i (by omega)) (f t (by omega))).2

theorem sameBefore (v : V) (t : ℕ) (f : Before t) :
    (trace t).2=(atTime v t).2 ∧ ∀ i, i<t → emit 0 i=emit v i := by
  refine ⟨(untilReport v t f).1,?_⟩
  intro i h
  rw [emits]
  exact (next (untilReport v i (fun j g => f j (by omega))) (f i h)).1

theorem pulse {t : ℕ} (p : alarm (trace t)) :
    emit 0 t=(false,true) ∧ emit 0 (t+1)=(false,false) ∧
    ¬alarm (trace (t+1)) ∧ trace (t+2)=(0,(trace t).2) := by
  rw [emits,emits,trace_succ,trace_succ,trace_succ]
  generalize trace t=x at p ⊢
  obtain ⟨s,f⟩ := x
  change s=12 ∧ f 0=false ∧ f 1=false at p
  obtain ⟨rfl,a,b⟩ := p
  let g (i : ℤ) := if i+1=0 then false else f (i+1)
  have e : go (12,f)=(2,g) := by
    simp only [go,a]
    rfl
  have u : g 0=false := b
  rw [e]
  refine ⟨?_,?_,?_,?_⟩
  · simp only [action,a];rfl
  · simp only [action,u];rfl
  · exact fun h => absurd h.1 (by decide : (2 : S)≠12)
  · simp only [go,u]
    refine Prod.ext rfl (funext fun i => ?_)
    change (if i+(-1)=0 then false else g (i+(-1)))=f i
    unfold g
    rw [show i+(-1)+1=i by omega]
    split_ifs <;> first | rfl | subst i;exact a.symm | rw [show i=1 by omega,b]

theorem originA {v : V} {t j : ℕ} (fast : 2≤v.val)
    (a : aligns v (trace t) (atTime v j)) (p : alarm (trace t)) :
    (atTime v j).1=0 ∧ emit v j=(true,false) ∧
    aligns v (trace (t+2)) (atTime v j) ∧ ¬alarm (trace (t+2)) := by
  have s := a.2.2
  rw [p.1,p.2.2] at s
  have y : (atTime v j).1=0 := by simpa [seats,show ¬v.val<2 by omega] using s
  have b : (atTime v j).2 0=false := by rw [←a.1,p.2.1]
  have w : ∀ v : V, inkDir (op v 0 false)=(true,false) := by decide +kernel
  obtain ⟨n,_,d,_⟩ := decode p
  have left : (trace t).2 (-1)=false := by rw [d]; simp [output]
  refine ⟨y,?_,?_,?_⟩
  · simp only [emit,lane,y,b];exact w v
  · rw [(pulse p).2.2.2]
    refine ⟨a.1,?_,?_⟩
    · simp [ready,left]
    · simp [seats,y]
  · rw [(pulse p).2.2.2];exact fun h => absurd h.1 (by decide : (0 : S)≠12)

theorem changed {t : ℕ} (f : Before t) (p : alarm (trace t)) :
    emit 1 t=(false,true) ∧ emit 1 (t+1)=(true,true) := by
  have a := untilReport 1 t f
  have g := a.2.2
  rw [p.1,p.2.2] at g
  have s : (atTime 1 t).1=12 := by simpa [seats] using g
  have b : (atTime 1 t).2 0=false := by rw [←a.1,p.2.1]
  have c : (atTime 1 t).2 1=false := by rw [←a.1,p.2.2]
  have r : op (1 : V) 12 false=(false,true,13) := by decide +kernel
  have h : lane 1 (atTime 1 t)=(false,true,13) := by rw [lane,s,b,r]
  constructor
  · rw [emit,h];rfl
  · rw [emit,time_succ,step,h]
    change inkDir (op (1 : V) 13 ((atTime 1 t).2 1))=(true,true)
    rw [c];decide +kernel

def AllAgree (v w : V) := ∀ i, emit v i=emit w i
def GB := ∀ n, ¬BadEven n

theorem first : ¬GB → ∃ t, Before t ∧ alarm (trace t) := by
  intro h
  have b : ∃ n, BadEven n := by by_contra g;exact h (fun n a => g ⟨n,a⟩)
  classical
  have e := signals.mpr b
  exact ⟨Nat.find e,fun i l => Nat.find_min e l,Nat.find_spec e⟩

theorem allIf (g : GB) (v : V) : AllAgree 0 v := by
  have no (i) (p : alarm (trace i)) : False := by
    obtain ⟨n,h,_⟩ := decode p
    exact g n h
  intro i
  exact (sameBefore v (i+1) (fun j _ => no j)).2 _ (by omega)

theorem compareZero (v : V) (ne : v≠0) : AllAgree 0 v ↔ GB := by
  refine ⟨?_,fun g => allIf g v⟩
  intro h
  by_contra g
  obtain ⟨t,f,p⟩ := first g
  by_cases e : v=1
  · subst v
    have a := h (t+1)
    rw [(pulse p).2.1,(changed f p).2] at a;contradiction
  have n0 : v.val≠0 := fun k => ne (Fin.ext k)
  have n1 : v.val≠1 := fun k => e (Fin.ext k)
  have a := h t
  rw [(pulse p).1,(originA (by omega) (untilReport v t f) p).2.1] at a;contradiction
end Shape107
#print axioms Shape107.compareZero
