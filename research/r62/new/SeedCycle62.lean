import SeedSense62
/-! New rightmost positions reached by a straight run of
one-preserving actions. The values written before this run are arbitrary. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9000
namespace Goldbach18.Seed62
open Twin33 Seed54 Cross49 Rise56 Seed59 Unit50 Seed60
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q a b n t u : ℕ}
  {x y : Config k} {i j : ℤ}
variable {s r : Fin k} {w : Bool}

lemma inc {x' : Config k} (g : Visit M x i n x') (e : Twin33.read M x'=some (w,true,s)) :
    Visit M x (i+1) (n+1) (move x' w 1 s) := by
  induction g with
  | atCell =>
    exact .before (by decide) e (show Visit M _ 0 0 _ from .atCell _)
  | @before x y i v d r t pos a _ ih =>
    refine .before (by omega) a ?_
    rw [show i+1-dir d=i-dir d+1 by omega]
    exact ih e

lemma onward (g : Visit M (ray o) (p+1) n x) (e : act M x.1 true=some (w,true,s)) :
    Visit M (ray o) (↑(p+1:ℕ)+1) (n+1) (move x w 1 s) := by
  have l : Twin33.read M x=some (w,true,s) := by
    unfold Twin33.read
    rwa [(both g).1 0 le_rfl]
  push_cast
  exact inc g l

theorem farther (g : Front M o p r) (e : act M r true=some (w,true,s)) :
    Front M o (p+1) s := by
  obtain ⟨n,x,h,rfl⟩ := g
  exact ⟨_,_,onward h e,rfl⟩

variable {A B G H I : Fin k}

theorem alternate (o1 : act M o true=some (true,true,A))
    (a1 : act M A true=some (true,true,B)) (b1 : act M B true=some (true,true,G))
    (g1 : act M G true=some (false,true,H)) (h1 : act M H true=some (true,true,I))
    (i1 : act M I true=some (true,true,H)) (j : ℕ) :
    Front M o (3+2*j) H ∧ Front M o (4+2*j) I := by
  have l : Twin33.read M (ray o)=some (true,true,A) := o1
  have start : Front M o 0 A :=
    ⟨_,_,show Visit M (ray o) (↑(0:ℕ)+1) 1 (move (ray o) true 1 A) from inc (.atCell _) l,rfl⟩
  induction j with
  | zero =>
    have f := farther (farther (farther start a1) b1) g1
    exact ⟨f,farther f h1⟩
  | succ j ih =>
    obtain ⟨_,f⟩ := ih
    have x := farther f i1
    have y := farther x h1
    rw [show 3+2*(j+1)=4+2*j+1 by omega,show 4+2*(j+1)=4+2*j+1+1 by omega]
    exact ⟨x,y⟩

end Goldbach18.Seed62
#print axioms Goldbach18.Seed62.farther
#print axioms Goldbach18.Seed62.alternate
