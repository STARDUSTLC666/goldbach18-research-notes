import Trio56
import TailRun56
import Route56
/-! After the eight answers, the merge from C(2,13) determines the
entire blank-tape alternative. This concerns a restricted controller. -/
set_option autoImplicit false
set_option maxHeartbeats 2700000
namespace Goldbach18.Port56Tail
open Port56
variable {f : Plug} {k : ℕ}

def Stop16 (f : Plug) := reaches (board f) (blank 5) (output 17 16)
def Escape (f : Plug) := Function.Injective (run (board f) (blank 5))

theorem disjoint (p : Stop16 f) (u : Escape f) : False := by
  obtain ⟨t,_,g⟩ := p
  have x : run (board f) (blank 5) (t+1)=none := by
    change (run (board f) (blank 5) t).bind (step (board f))=none
    rw [g]
    exact halt f 16
  have y : run (board f) (blank 5) (t+1+1)=none := by rw [run_add _ _ (t+1),x];rfl
  have := u (x.trans y.symm)
  omega

theorem probe (d : Reader f k) (hk : k≤7) (h : Nine f) :
    (RightAtTwo f 13 ↔ Escape f) ∧ (¬RightAtTwo f 13 ↔ Stop16 f) := by
  have g : (RightAtTwo f 13 ∧ Escape f) ∨ (¬RightAtTwo f 13 ∧ Stop16 f) := by
    rcases tests d hk h with a|a|a
    · right
      refine ⟨?_,terminal_A a⟩
      rw [a.exact (by decide)]
      unfold A
      decide +kernel
    · left
      refine ⟨?_,injective_B a⟩
      rw [a.exact (by decide)]
      unfold B
      decide +kernel
    right
    refine ⟨?_,terminal_F a⟩
    rw [a.exact (by decide)]
    unfold F
    decide +kernel
  have := @disjoint f
  tauto

theorem probe_routed (r : Routed f) (h : Nine f) :
    ¬RightAtTwo f 11 ∧ (grows f 2 13 ↔ Escape f) ∧ (drops f 2 13 ↔ Stop16 f) := by
  obtain ⟨d⟩ := r.reader
  obtain ⟨a,b⟩ := probe d le_rfl h
  have pr : Nat.Prime 13 := by decide
  have eq : RightAtTwo f 13 ↔ grows f 2 13 :=
    ⟨fun u => u.1 pr,fun u => ⟨fun _ => u,fun g => (g pr).elim⟩⟩
  have p := d.test.progress
  have e := p.exclusive (by decide : 2≤13)
  have g := p 2 13 le_rfl (by decide)
  exact ⟨miss11 d le_rfl h,eq.symm.trans a,by rw [←b,eq];tauto⟩

end Goldbach18.Port56Tail
#print axioms Goldbach18.Port56Tail.probe
#print axioms Goldbach18.Port56Tail.probe_routed
