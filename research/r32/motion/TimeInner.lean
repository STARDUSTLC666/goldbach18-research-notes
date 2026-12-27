import ReturnRank
import TickBound
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace New18.Room.Time32
open Motion
variable {x y : Conf} {u s a b n t d m : ℕ}

def work (m : ℕ) := (m+2)*(2*m+7)

lemma end_scan (l r : Tape) (hd : 0<d) (e : t+d+1=n) :
    ∃ y, y.s=.D ∧ run step (trial l r t d) (Tick.scan n t d).2=y := by
  induction d generalizing t with
  | zero => omega
  | succ d ih =>
    have h := Tick.part_time l r n t (d+1) hd e
    by_cases v : d+1∣n
    · simp only [Tick.scan,ite_eq_left v] at h ⊢
      exact ⟨_,rfl,(h.erase (by intro z;cases z)).1⟩
    have p : 0<d := by
      by_contra! z
      exact v (by rw [show d=0 by omega];exact one_dvd n)
    obtain ⟨y,f,g⟩ := ih p (t:=t+1) (by omega)
    simp only [Tick.scan,ite_eq_right v,Nat.add_sub_cancel] at h ⊢
    exact ⟨_,f,by rw [run_add,(h.erase (by intro z;cases z)).1,g]⟩

lemma inner_end (l r : Tape) (h : t+1+a+b≤m) :
    ∃ j≤(m+1)*work m, (run step (inner l r 0 (t+1) a b) j).s=.D := by
  have z : m+5 ≤ work m := by unfold work;nlinarith
  have z1 : work m≤ (m+1)*work m := Nat.le_mul_of_pos_left _ (by omega)
  cases b with
  | zero =>
    have e := doneTrace l r t a
    refine ⟨1+(t+1+(1+1)),by omega,?_⟩
    rw [(e.erase (by intro k;cases k)).1];rfl
  | succ b =>
    have e := failTrace l r t a b
    let n := t+1+(a+(b+1))+1
    obtain ⟨y,f,g⟩ := end_scan l r (d:=a+(b+1)) (t:=t+1) (n:=n) (by omega) rfl
    have y1 := Tick.scan_le (d:=a+(b+1)) (t:=t+1) (n:=n) rfl
    have w : (Tick.scan n (t+1) (a+(b+1))).2 ≤ m*work m := by
      refine y1.trans (Nat.mul_le_mul (by omega) ?_)
      unfold n work
      apply Nat.mul_le_mul <;> omega
    refine ⟨1+(t+1+(1+(1+(b+(1+a)))))+(Tick.scan n (t+1) (a+(b+1))).2,?_,by
      rw [run_add,(e.erase (by intro k;cases k)).1,g];exact f⟩
    rw [Nat.add_mul,one_mul]
    omega


theorem from_inner (l r : Tape) (h : u+s+a+b≤m) (v : 1≤s) :
    ∃ j≤(m+2)*work m, (run step (inner l r u s a b) j).s=.D := by
  have init := (Tick.inner_time l r (a+b+1) u s a b rfl).erase (by intro e; cases e)
  have sm : Tick.inside u s a b ≤ work m := by
    apply (Tick.inside_le u s a b).trans
    unfold work
    apply Nat.mul_le_mul <;> omega
  rw [show u+s=u+s-1+1 by omega] at init
  have : (a+u)%(a+b+1)<a+b+1 := Nat.mod_lt _ (by omega)
  obtain ⟨j,bj,et⟩ := inner_end l r (t:=u+s-1) (a:=(a+u)%(a+b+1))
    (b:=a+b+1-1-(a+u)%(a+b+1)) (m:=m) (by omega)
  refine ⟨Tick.inside u s a b+j,?_,by rw [run_add,init.1,et]⟩
  rw [show m+2=(m+1)+1 by omega,Nat.add_mul,one_mul]
  omega
end New18.Room.Time32
#print axioms New18.Room.Time32.end_scan
#print axioms New18.Room.Time32.from_inner
