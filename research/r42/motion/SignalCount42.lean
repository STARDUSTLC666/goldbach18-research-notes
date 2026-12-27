import SignalPatch42
/-! The covering constraints x[i] or x[i+4] or x[i+5] require
at least ceil(k/3)+1 left probes inside the run, for k at least eight. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
set_option synthInstance.maxSize 4096
namespace New18.Room.Probe42
open Finset
private def reserve : Bool → Bool → Bool → Bool → Bool → ℕ
  | false,false,false,false,false => 0
  | false,false,false,false,true => 1
  | false,false,false,true,false => 2
  | false,false,false,true,true => 2
  | false,false,true,false,false => 0
  | false,false,true,false,true => 3
  | false,false,true,true,false => 3
  | false,false,true,true,true => 3
  | false,true,false,false,false => 1
  | false,true,false,false,true => 1
  | false,true,false,true,false => 4
  | false,true,false,true,true => 4
  | false,true,true,false,false => 3
  | false,true,true,false,true => 4
  | false,true,true,true,false => 4
  | false,true,true,true,true => 4
  | true,false,false,false,false => 0
  | true,false,false,false,true => 2
  | true,false,false,true,false => 2
  | true,false,false,true,true => 2
  | true,false,true,false,false => 3
  | true,false,true,false,true => 5
  | true,false,true,true,false => 5
  | true,false,true,true,true => 5
  | true,true,false,false,false => 1
  | true,true,false,false,true => 4
  | true,true,false,true,false => 5
  | true,true,false,true,true => 5
  | true,true,true,false,false => 3
  | true,true,true,false,true => 5
  | true,true,true,true,false => 5
  | true,true,true,true,true => 5

private theorem transit : ∀ a b c d e f : Bool, a=true ∨ e=true ∨ f=true →
    1+reserve a b c d e ≤ 3*a.toNat + reserve b c d e f := by
  decide +kernel

private theorem base : ∀ a b c d e f g h i j l : Bool,
    (a=true ∨ e=true ∨ f=true) → (b=true ∨ f=true ∨ g=true) →
    (c=true ∨ g=true ∨ h=true) → (d=true ∨ h=true ∨ i=true) →
    (e=true ∨ i=true ∨ j=true) → (f=true ∨ j=true ∨ l=true) →
    (g=true ∨ l=true ∨ false=true) → (h=true ∨ false=true ∨ false=true) →
    8+3+reserve a b c d e ≤ 3*(a.toNat+b.toNat+c.toNat+d.toNat+e.toNat+f.toNat+
      g.toNat+h.toNat+i.toNat+j.toNat+l.toNat) := by
  decide +kernel

def covers (k : ℕ) (b : ℕ → Bool) :=
  b (k+3)=false ∧ b (k+4)=false ∧
  ∀ j<k, b j=true ∨ b (j+4)=true ∨ b (j+5)=true

def reads (b : ℕ → Bool) (k : ℕ) : ℕ := ∑ j ∈ range k, (b j).toNat

private theorem reserve_bound (k : ℕ) (p : 8≤k) (b : ℕ → Bool) (h : covers k b) :
    k+3+reserve (b 0) (b 1) (b 2) (b 3) (b 4) ≤ 3*reads b (k+3) := by
  induction k,p using Nat.le_induction generalizing b with
  | base =>
    obtain ⟨u,v,e⟩ := h
    have r := e 6 (by decide)
    have s := e 7 (by decide)
    rw [show 6+5=8+3 by rfl,u] at r
    rw [show 7+4=8+3 by rfl,show 7+5=8+4 by rfl,u,v] at s
    have g := base (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8) (b 9) (b 10)
      (e 0 (by decide)) (e 1 (by decide)) (e 2 (by decide))
      (e 3 (by decide)) (e 4 (by decide)) (e 5 (by decide)) r s
    simpa only [reads,sum_range_succ,sum_range_zero,zero_add] using g
  | succ k p ih =>
    have v := transit (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (h.2.2 0 (by omega))
    have a : covers k (fun j => b (j+1)) := ⟨h.1,h.2.1,fun j l => h.2.2 (j+1) (by omega)⟩
    have e := ih _ a
    change k+3+reserve (b 1) (b 2) (b 3) (b 4) (b 5) ≤ 3*reads (fun j => b (j+1)) (k+3) at e
    have u : reads b (k+1+3) = reads (fun j => b (j+1)) (k+3) + (b 0).toNat := by
      rw [show k+1+3=k+3+1 by omega,reads,sum_range_succ',reads]
    rw [u]
    omega

theorem probe_bound {k : ℕ} {b : ℕ → Bool} (p : 8≤k) (h : covers k b) :
    k+3 ≤ 3*reads b (k+3) :=
  le_trans (Nat.le_add_right _ _) (reserve_bound k p b h)

end New18.Room.Probe42
#print axioms New18.Room.Probe42.probe_bound
