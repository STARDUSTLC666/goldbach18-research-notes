import DriftSeven59
/-! Exactness under progress alone. The witnesses deliberately accept
every parameter. They are not solutions of the update specification. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
namespace Goldbach18.Drift59
open Port56 Function Powers58 Finset

def ring (x y z t : Fin 18) : Plug
  | 6 => (some (false,true,14),some (true,true,7))
  | 7 => (some (false,true,14),some (true,true,x))
  | 8 => (some (false,true,14),some (true,true,y))
  | 10 => (some (false,true,14),some (true,true,11))
  | 11 => (some (false,true,14),some (true,true,12))
  | 12 => (some (false,true,14),some (true,true,z))
  | 13 => (some (false,true,14),some (true,true,t))
  | _ => (none,none)

def sevenRing := ring 8 10 13 6
def twoFive := ring 6 10 13 8
def threeFour := ring 8 6 13 10

def Closed (g : Plug) := ∀ s ∈ free, act (board g) s false = some (false,true,14) ∧
    ∃ t ∈ free, act (board g) s true = some (true,true,t)

instance (g : Plug) : Decidable (Closed g) := by unfold Closed;infer_instance

theorem accept {g : Plug} (h : Closed g) : Test g (fun _ => True) := by
  have sweep (n : ℕ) (l r : Bits) (s : Fin 18) (hs : s ∈ free) :
      Run (board g) (R s l (one n (false::r))) (R 14 (false::one n l) r) := by
    induction n generalizing l s with
    | zero => exact Run.ofGo (Go.stepR (h _ hs).1 l r)
    | succ n ih =>
      obtain ⟨t,ht,a⟩ := (h _ hs).2
      have z := (Run.ofGo (Go.stepR a l (one n (false::r)))).trans (ih (true::l) t ht)
      unfold one at z
      rw [rep_push] at z
      exact z
  constructor
  · intro a l r _
    have z := sweep a (true::true::true::false::l) r 6 (by decide)
    unfold one at z
    rw [rep_push,rep_push,rep_push] at z
    exact z
  intro a l r e
  exact (e trivial).elim

theorem witnessed : Progress sevenRing ∧ Progress twoFive ∧ Progress threeFour :=
  ⟨(accept (g:=sevenRing) (by decide +kernel)).progress,
    (accept (g:=twoFive) (by decide +kernel)).progress,
    (accept (g:=threeFour) (by decide +kernel)).progress⟩

lemma cycle {M : Machine 18} {s : Fin 18} {p : ℕ} (lo : 1 < p)
    (go : (follow M)^[p] s = s) (dist : travel M s p = p)
    (first : ∀ k ∈ Ico 1 p, (follow M)^[k] s ≠ s) : p ∈ strides M := by
  have per : IsPeriodicPt (follow M) p s := go
  have a := per.minimalPeriod_le (by omega)
  have b := per.minimalPeriod_pos (by omega)
  have e : minimalPeriod (follow M) s = p := by
    by_contra ne
    exact first _ (mem_Ico.mpr ⟨b,by omega⟩) iterate_minimalPeriod
  exact belongs.mpr ⟨lo,s,by unfold drift;rw [e,dist,Int.natAbs_natCast]⟩

theorem paid7 : 7 ∈ strides (board sevenRing) :=
  cycle (s:=6) (by decide) rfl rfl (by decide +kernel)
theorem paid25 : 2 ∈ strides (board twoFive) ∧ 5 ∈ strides (board twoFive) :=
  ⟨cycle (s:=6) (by decide) rfl rfl (by decide +kernel),
    cycle (s:=8) (by decide) rfl rfl (by decide +kernel)⟩
theorem paid34 : 3 ∈ strides (board threeFour) ∧ 4 ∈ strides (board threeFour) :=
  ⟨cycle (s:=6) (by decide) rfl rfl (by decide +kernel),
    cycle (s:=10) (by decide) rfl rfl (by decide +kernel)⟩

theorem sharp : IsGreatest {c : ℕ | ∃ g, Progress g ∧ cost (strides (board g))=c} 7 := by
  constructor
  · have l : 7 ≤ cost (strides (board sevenRing)) :=
      single_le_sum (f:=fun n => n) (fun _ _ => Nat.zero_le _) paid7
    exact ⟨_,witnessed.1,le_antisymm (seven witnessed.1) l⟩
  rintro c ⟨g,h,rfl⟩
  exact seven h

end Goldbach18.Drift59
#print axioms Goldbach18.Drift59.witnessed
#print axioms Goldbach18.Drift59.sharp
#print axioms Goldbach18.Drift59.paid25
#print axioms Goldbach18.Drift59.paid34
