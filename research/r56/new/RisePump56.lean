import RiseSpan56
/-! Linear bound in the number of cells inserted into the first block. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Goldbach18.Rise56
open Seed55 Seed56
variable {k : ℕ} {M : Machine k} {o : Fin k} {x y : A k} {L : Logs k}
  {p q r s n d : ℕ} {i j : ℤ} {c : Zone}

def Cheap (M : Machine k) (o : Fin k) (p q r s n d : ℕ) (c : Zone) : Prop :=
  ∀ a : ℕ, ∃ t, run M (pair o (p+d*a) q) t=
    some (pair o (r+front c (d*a)) (s+back c (d*a))) ∧ t ≤ (2*n+d*a+1)*n

theorem cheap (w : Walk M x y n L) (p0 : x.p=0)
    (a : Seed55.view x=pair o p q) (b : Seed55.view y=pair o r s)
    (lo : 0 < i) (lt : i < j) (hi : j≤(p:ℤ)+1)
    (reg : In c y r s i j) (eq : L i=L j) :
    Cheap M o p q r s n (j-i).toNat c := by
  let d := (j-i).toNat
  let P (u : ℕ) := ∃ x' y' t L', Walk M x' y' t L' ∧ x'.p=0 ∧
    Seed55.view x'=pair o (p+u) q ∧
    Seed55.view y'=pair o (r+front c u) (s+back c u) ∧
    In c y' (r+front c u) (s+back c u) i j ∧ L' i=L' j ∧ Cap L' n u
  have h (l : ℕ) : P (d*l) := by
    induction l with
    | zero =>
      simp only [Nat.mul_zero]
      have z : front c 0=0 := by simp [front]
      have z' : back c 0=0 := by simp [back]
      unfold P
      rw [z,z',Nat.add_zero,Nat.add_zero,Nat.add_zero]
      exact ⟨x,y,n,L,w,p0,a,b,reg,eq,initial w p0⟩
    | succ l ih =>
      obtain ⟨x',y',_,L',g,px,f,h,e,m,cap⟩ := ih
      obtain ⟨t,T,path,same,budget⟩ := cap.splice g px lo lt m
      have start : In .front x' (p+d*l) q i j := ⟨by omega,by omega⟩
      unfold P
      rw [Nat.mul_succ,show front c (d*l+d)=front c (d*l)+front c d by
        unfold front;split <;> simp,show back c (d*l+d)=back c (d*l)+back c d by
        unfold back;split <;> simp,←Nat.add_assoc,←Nat.add_assoc,←Nat.add_assoc]
      exact ⟨_,_,t,T,path,by rw [cut_pos,px,ite_eq_left (by omega)],cut_pair f start lt,
        cut_pair h e lt,stable e lt,same,budget⟩
  intro l
  obtain ⟨_,_,t,_,g,_,f,u,_,_,cap⟩ := h l
  exact ⟨t,by rw [←f,←u];exact g.run_eq,cap.cost g⟩

end Goldbach18.Rise56
#print axioms Goldbach18.Rise56.cheap
