import RiseLeft56
import SeedKey56
/-! A repeated crossing list in the right input block cannot
accompany an increase of the total. The left block has a parity test. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Goldbach18.Rise56
open Seed56 Seed55 Cross49
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q r s n : ℕ}
  {c : Zone} {i j : ℤ} {x y : A k} {L : Logs k}

lemma back_path (h : Record M o p q r s c i j) (lo : (p:ℤ)+2 ≤ i)
    (lt : i < j) (hi : j≤(p:ℤ)+q+3) : Path M o p q r s (j-i).toNat c := by
  intro u
  have g := h.repeat_run lo lt hi u
  cases c <;> simpa only [front,back,reduceCtorEq,↓reduceIte,Nat.zero_mul] using g

lemma add_left (h : Record M o p q r s c i j) (lo : 0 < i)
    (lt : i < j) (hi : j≤(p:ℤ)+1) :
    Record M o (p+(j-i).toNat) q (r+front c (j-i).toNat) (s+back c (j-i).toNat) c i j := by
  obtain ⟨u,v,t,T,g,p0,a,b,e,f⟩ := h
  obtain ⟨_,_,g',eq⟩ := splice g p0 lo lt e
  have t : In .front u p q i j := ⟨by omega,by omega⟩
  have start : Seed55.view (cut u i j)=pair o (p+(j-i).toNat) q := cut_pair a t lt
  refine ⟨_,_,_,_,g',?_,start,cut_pair b f lt,eq,stable f lt⟩
  rw [cut_pos,p0,ite_eq_left (by omega)]

lemma left_path (h : Record M o p q r s c i j) (lo : 0 < i)
    (lt : i < j) (hi : j≤(p:ℤ)+1) : Left M o p q r s (j-i).toNat c := by
  intro u
  apply Record.run_eq (i:=i) (j:=j) (z:=c)
  induction u with
  | zero => simpa [front,back]
  | succ u ih =>
    have v := add_left ih lo lt (by omega)
    cases c <;> simpa only [Nat.mul_succ,front,back,reduceCtorEq,↓reduceIte,
      Nat.add_zero,←Nat.add_assoc] using v

theorem no_copy (v : Valid M o z) (hp : 1≤p) (hq : 2≤q) (hr : 1 ≤ r) (hs : 2 ≤ s)
    (big : p+q<r+s) (w : Walk M x y n L) (p0 : x.p=0)
    (a : Seed55.view x=pair o p q) (b : Seed55.view y=pair o r s)
    (lo : (p:ℤ)+2 ≤ i) (lt : i < j) (hi : j≤(p:ℤ)+q+3)
    (e : region y r s i=region y r s j) : L i≠L j := by
  intro h
  have recd : Record M o p q r s (region y r s i) i j :=
    ⟨x,y,n,L,w,p0,a,b,h,same_region e⟩
  exact forbid v hp hq hr hs (by omega) big (back_path recd lo lt hi)

theorem must_even (v : Valid M o z) (hp : 2≤p) (hq : 2≤q) (hr : 1 ≤ r) (hs : 2 ≤ s)
    (big : p+q<r+s) (w : Walk M x y n L) (p0 : x.p=0)
    (a : Seed55.view x=pair o p q) (b : Seed55.view y=pair o r s)
    (lo : 0 < i) (lt : i < j) (hi : j≤(p:ℤ)+1)
    (e : region y r s i=region y r s j) (eq : L i=L j) :
    (p+q)%2=0 ∧ (j-i).toNat%2=0 := by
  have recd : Record M o p q r s (region y r s i) i j :=
    ⟨x,y,n,L,w,p0,a,b,eq,same_region e⟩
  exact (left_path recd lo lt hi).parity v hp hq hr hs (by omega) big

end Goldbach18.Rise56
#print axioms Goldbach18.Rise56.back_path
#print axioms Goldbach18.Rise56.left_path
#print axioms Goldbach18.Rise56.no_copy
#print axioms Goldbach18.Rise56.must_even
