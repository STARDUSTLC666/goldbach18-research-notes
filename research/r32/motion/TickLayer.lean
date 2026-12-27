import TickControl
import RunMeet
/-! The layer cost is a total natural-valued function even after an
arithmetic failure. Its interpretation as elapsed time uses the prefix
hypothesis explicitly. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace New18.Tick
open Orbit
variable {p q n k : ℕ}

def layer : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, _ => 0
  | p+2, q => turn (p+2) q +
      if (p+2).Prime ∧ q.Prime then 0 else layer (p+1) (q+1)

theorem layer_exact (hp : 1 ≤ p) (hq : 2 ≤ q) :
    (Winning p q → At (pair p q) (pair (p+q) 2) (layer p q)) ∧
    (¬Winning p q → At (pair p q) (trap (p+q)) (layer p q)) := by
  induction p generalizing q with
  | zero => omega
  | succ p ih =>
    cases p with
    | zero =>
      constructor
      · rintro ⟨u,_,a,_,_,b⟩
        have := a.two_le
        omega
      intro _
      unfold trap
      rw [show 1+q-1=q by omega]
      rfl
    | succ p =>
      have h := turn_time (show 2 ≤ p+2 by omega) hq
      rw [layer]
      by_cases w : (p+2).Prime ∧ q.Prime
      · rw [ite_eq_left w,Nat.add_zero]
        rw [ite_eq_left w] at h
        exact ⟨fun _ => h,fun no => False.elim (no ⟨_,_,w.1,w.2,rfl,le_rfl⟩)⟩
      rw [ite_eq_right w]
      rw [ite_eq_right w,show p+2-1=p+1 by omega] at h
      have z := ih (q:=q+1) (by omega) (by omega)
      constructor
      · rintro ⟨u,v,a,b,c,d⟩
        have le : u ≤ p+1 := by
          by_contra bad
          exact w ⟨by rwa [show p+2=u by omega],by rwa [show q=v by omega]⟩
        have t := z.1 ⟨u,v,a,b,by omega,le⟩
        rw [show p+1+(q+1)=p+2+q by omega] at t
        exact join h t
      intro no
      have w' : ¬Winning (p+1) (q+1) := by
        rintro ⟨u,v,a,b,c,d⟩
        exact no ⟨u,v,a,b,by omega,by omega⟩
      have t := z.2 w'
      rw [show p+1+(q+1)=p+2+q by omega] at t
      exact join h t

def width (k : ℕ) := layer (2*k+2) 2

theorem width_pos (k : ℕ) : 0 < width k := by
  rw [width,layer]
  exact Nat.add_pos_left (turn_pos _ _) _

theorem succeeded (h : Represents (2*k+4)) :
    At (pair (2*k+2) 2) (pair (2*(k+1)+2) 2) (width k) := by
  have w : Winning (2*k+2) 2 := by
    obtain ⟨a,b,pa,pb,e⟩ := h
    have := pb.two_le
    exact ⟨a,b,pa,pb,by omega,by omega⟩
  have t := (layer_exact (by omega) (by decide)).1 w
  rw [show 2*k+2+2=2*(k+1)+2 by omega] at t
  exact t

theorem failed (h : ¬Represents (2*k+4)) :
    At (pair (2*k+2) 2) (pair 1 (2*k+3)) (width k) := by
  have w : ¬Winning (2*k+2) 2 := fun z => h (represented (p:=2*k+2) (q:=2) z)
  have t := (layer_exact (by omega) (by decide)).2 w
  unfold trap at t
  rw [show 2*k+2+2-1=2*k+3 by omega] at t
  exact t

def schedule : ℕ → ℕ
  | 0 => 26
  | k+1 => schedule k + width k

theorem increasing : StrictMono schedule :=
  strictMono_nat_of_lt_succ (fun k => by rw [schedule]; exact Nat.lt_add_of_pos_right (width_pos k))

def Prior (k : ℕ) : Prop := ∀ n, n < 2*k+4 → n%2=0 → 4≤n → Represents n

theorem arrive (h : Prior k) :
    At blank (pair (2*k+2) 2) (schedule k) := by
  induction k with
  | zero => exact boot
  | succ k ih =>
    rw [schedule]
    exact join (ih (fun n b => h n (by omega))) (succeeded (h _ (by omega) (by omega) (by omega)))

theorem at_bad (h : FirstBad (2*k+4)) :
    run step blank (schedule (k+1)) = pair 1 (2*k+3) := by
  rw [schedule]
  exact join (arrive h.2.2.2) (failed h.2.2.1)

end New18.Tick
#print axioms New18.Tick.layer_exact
#print axioms New18.Tick.arrive
#print axioms New18.Tick.at_bad
