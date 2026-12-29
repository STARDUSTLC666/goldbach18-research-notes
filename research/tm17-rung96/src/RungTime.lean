import RungSeed
import RungProof
/-! A lower bound on the time spent by a genuine run. Each candidate
uses a left test. In its first passes no trial divisor is small enough
to divide the input, independently of the later decisions. -/
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 6200
namespace TM17.Rung
open Split (sweepCost passCost trialCost testTime)

theorem floorSweep (e t : ℕ) : (2*e+7)*t≤sweepCost e t := by
  induction t with
  | zero => simp [sweepCost]
  | succ t ih =>
    rw [sweepCost,Nat.mul_succ]
    have := Nat.mod_le t (e+1)
    split <;> omega

theorem bulk (i t e : ℕ) (ht : t+i≤12800) (hs : 25603≤e+t+2) :
    25600*((i*t)+(i*(i-1))/2) ≤ trialCost e t := by
  induction i generalizing e t with
  | zero => simp
  | succ i ih =>
    obtain ⟨u,rfl⟩ : ∃ u,e=u+1 := ⟨e-1,by omega⟩
    have h : t%(u+2)≠u+1 := by rw [Nat.mod_eq_of_lt (by omega)];omega
    rw [trialCost,ite_eq_right h,passCost]
    have rest := ih (t+1) u (by omega) (by omega)
    have a := (Nat.mul_le_mul_right t (show 25600≤2*(u+1)+7 by omega)).trans (floorSweep (u+1) t)
    rw [Nat.succ_mul i t, Nat.succ_sub_one]
    rw [Nat.mul_succ i t] at rest
    have e : (i+1)*i=i*(i-1)+2*i := by
      cases i with
      | zero => rfl
      | succ j =>
        rw [Nat.succ_mul (j+1) (j+1), Nat.mul_succ (j+1) j, Nat.succ_sub_one]
        omega
    omega

theorem huge {p : ℕ} (hp : 25603≤p) : 2096988160000≤testTime p := by
  have g := bulk 12800 0 (p-2) (by omega) (by omega)
  exact g

def ticks (x y : Config 17) :=
  ∃ t, 2096988160000≤t ∧ run table x t=some y

theorem charge {p n : ℕ} (hp : 25603≤p) (hi : p+2≤n) (ev : 2∣n) :
    ∃ m, (m=n ∨ m=n+2) ∧ ticks (candidate n p) (candidate m (p-1)) := by
  have u := huge hp
  have lo : 2≤p := by omega
  have hq : 2≤n-p := by omega
  by_cases x : p.Prime
  · by_cases y : (n-p).Prime
    · have a := x.eq_two_or_odd
      have b := y.eq_two_or_odd
      have g := rise x y (by omega) [false] []
      refine ⟨n+2,Or.inr rfl,bothCost p (n-p)+1+turnTime (n-p),?_,?_⟩
      · unfold bothCost leftCost;omega
      unfold candidate
      rw [pad p,show n+2-(p-1)=n-p+3 by omega]
      exact iterate_sound g
    refine ⟨n,Or.inl rfl,rightTime p (n-p),by unfold rightTime bothCost leftCost;omega,?_⟩
    unfold candidate
    rw [show n-(p-1)=n-p+1 by omega]
    exact iterate_sound (badRight x hq y [false] [])
  refine ⟨n,Or.inl rfl,leftTime p,by unfold leftTime leftCost;omega,?_⟩
  unfold candidate
  rw [show n-(p-1)=n-p+1 by omega]
  exact iterate_sound (badLeft lo x (n-p) [false] [])

theorem many (j p n : ℕ) (hp : 25602+j≤p) (hi : p+2≤n) (ev : 2∣n) :
    ∃ t c, 2096988160000*j≤t ∧ run table (candidate n p) t=some c := by
  induction j generalizing p n with
  | zero => exact ⟨0,_,by omega,rfl⟩
  | succ j ih =>
    obtain ⟨m,eq,t,lo,g⟩ := charge (by omega : 25603≤p) hi ev
    obtain ⟨u,c,b,h⟩ := ih (p-1) m (by omega) (by omega) (by omega)
    exact ⟨t+u,c,by omega,by rw [run_add,g];exact h⟩

theorem late {x y : Config 17} {t j : ℕ} (h : HaltAt x t)
    (path : run table x j=some y) : j≤t := by
  obtain ⟨z,a,d⟩ := h
  have endstep : run table x (t+1)=none := by rw [run_add,a];exact d
  by_contra tiny
  rw [show j=t+1+(j-(t+1)) by omega,run_add,endstep] at path
  contradiction

theorem longRun {t : ℕ} (h : HaltAt (seed 51206) t) :
    53682896896000000≤t := by
  have p : Nat.Prime (51206-3) := primeSound (x:=invL 0) (by decide +kernel)
  have st := launchThree (by decide : 6≤51206) (by decide) p
  obtain ⟨u,c,b,path⟩ := many 25600 51202 51208 (by omega) (by omega) (by omega)
  have all : run table (seed 51206) (startTime (51206-2)+u)=some c := by
    rw [run_add,st];exact path
  have le := late h all
  omega
end TM17.Rung
#print axioms TM17.Rung.longRun
