import SeedAP56
/-! Repeat the splice without changing the two crossing lists or
the terminal region containing the two boundaries. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Goldbach18.Seed56
open Seed55
variable {k : ℕ} {M : Machine k} {o : Fin k} {p q a b : ℕ} {i j : ℤ} {z : Zone}

def Record (M : Machine k) (o : Fin k) (p q a b : ℕ) (z : Zone) (i j : ℤ) :=
  ∃ x y n L, Walk M x y n L ∧ x.p=0 ∧ Seed55.view x=pair o p q ∧
    Seed55.view y=pair o a b ∧ L i=L j ∧ In z y a b i j

theorem Record.run_eq (h : Record M o p q a b z i j) :
    ∃ n, run M (pair o p q) n=some (pair o a b) := by
  obtain ⟨x,y,n,L,g,_,u,w,_⟩ := h
  exact ⟨n,by rw [←u,←w]; exact g.run_eq⟩

theorem Record.more (h : Record M o p q a b z i j) (left : (p:ℤ)+2 ≤ i)
    (lt : i < j) (right : j ≤ (p:ℤ)+q+3) :
    Record M o p (q+(j-i).toNat) (a+front z (j-i).toNat) (b+back z (j-i).toNat) z i j := by
  obtain ⟨x,y,n,L,g,p0,u,w,e,c⟩ := h
  obtain ⟨t,L',g',e'⟩ := splice g p0 (by omega) lt e
  have H : In .back x p q i j := ⟨by omega,by omega⟩
  have start : Seed55.view (cut x i j)=pair o p (q+(j-i).toNat) := cut_pair u H lt
  refine ⟨_,_,_,_,g',?_,start,cut_pair w c lt,e',stable c lt⟩
  rw [cut_pos,p0,ite_eq_left (by omega)]

theorem Record.repeat_run (h : Record M o p q a b z i j) (left : (p:ℤ)+2 ≤ i)
    (lt : i < j) (right : j ≤ (p:ℤ)+q+3) (l : ℕ) :
    ∃ n, run M (pair o p (q+(j-i).toNat*l)) n =
      some (pair o (a+front z (j-i).toNat*l) (b+back z (j-i).toNat*l)) := by
  apply Record.run_eq (i:=i) (j:=j) (z:=z)
  induction l with
  | zero => simpa
  | succ l ih =>
    rw [Nat.mul_succ,Nat.mul_succ,Nat.mul_succ,←Nat.add_assoc,←Nat.add_assoc,←Nat.add_assoc]
    exact ih.more left lt (by omega)

end Goldbach18.Seed56
#print axioms Goldbach18.Seed56.Record.repeat_run
