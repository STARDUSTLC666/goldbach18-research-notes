import SeedSplit55
/-! Splice at any two positive boundaries with the same crossing list.
Classify a terminal two-block word by the four constant regions outside
the isolated zero between blocks. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Goldbach18.Seed56
open Seed55
variable {k : ℕ} {M : Machine k} {x y : A k} {L : Logs k} {n p q : ℕ}
  {o : Fin k} {i j : ℤ}

def Family (M : Machine k) (o : Fin k) (p q a b d : ℕ) :=
  ∀ j : ℕ, ∃ n, run M (pair o p (q+d*j)) n = some (pair o a (b+d*j))

theorem splice (g : Walk M x y n L) (p0 : x.p=0) (lo : 0 < i)
    (lt : i < j) (eq : L i=L j) :
    ∃ n' L', Walk M (cut x i j) (cut y i j) n' L' ∧ L' i=L' j := by
  have l : side (offset x j).p = true := by simp [offset,side,p0];omega
  have m : side (offset x i).p = true := by simp [offset,side,p0];omega
  obtain ⟨_,t,path⟩ := fuseAux (n+n) (g.shift j) (g.shift i) l m
    (by simp [eq]) le_rfl
  refine ⟨t,_,path.shift (-j),?_⟩
  simp only [blend,side,decide_eq_true_eq]
  rw [ite_eq_left (by omega),ite_eq_left (by omega)]
  simpa using eq

inductive Zone
  | before | front | back | beyond
  deriving DecidableEq

def region (x : A k) (p q : ℕ) (i : ℤ) : Zone :=
  if i ≤ x.p then .before else if i ≤ x.p+p+1 then .front
  else if i ≤ x.p+p+q+3 then .back else .beyond

def In (z : Zone) (x : A k) (p q : ℕ) (i j : ℤ) : Prop :=
  match z with
  | .before => j ≤ x.p
  | .front => x.p < i ∧ j ≤ x.p+p+1
  | .back => x.p+p+2 ≤ i ∧ j ≤ x.p+p+q+3
  | .beyond => x.p+p+q+3 ≤ i

def front (z : Zone) (t : ℕ) := if z=.front then t else 0
def back (z : Zone) (t : ℕ) := if z=.back then t else 0

variable {z : Zone}

theorem same_region (h : region x p q i=region x p q j) :
    In (region x p q i) x p q i j := by
  unfold region at *
  split_ifs at h ⊢ <;> simp only [In] <;> omega

theorem stable (h : In z x p q i j) (lt : i < j) :
    In z (cut x i j) (p+front z (j-i).toNat) (q+back z (j-i).toNat) i j := by
  cases z <;> simp [In,front,back,cut_pos] at h ⊢ <;> split <;> omega

theorem cut_pair (h : Seed55.view x=pair o p q) (w : In z x p q i j) (lt : i < j) :
    Seed55.view (cut x i j)=pair o (p+front z (j-i).toNat) (q+back z (j-i).toNat) := by
  have t (r : ℤ) : x.tape r = (pair o p q).2 (r-x.p) := by
    simpa only [Seed55.view,sub_add_cancel] using congrFun (congrArg Prod.snd h) (r-x.p)
  refine Prod.ext (cut_q x i j |>.trans (congrArg Prod.fst h)) ?_
  funext r
  simp only [Seed55.view,cut_pos,cut_tape,t,pair]
  cases z <;> simp only [In] at w <;>
    simp only [front,back,reduceCtorEq,↓reduceIte] <;> split_ifs <;> simp only [decide_eq_decide] <;> omega

end Goldbach18.Seed56
#print axioms Goldbach18.Seed56.splice
#print axioms Goldbach18.Seed56.cut_pair
