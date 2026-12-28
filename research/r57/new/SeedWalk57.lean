import SeedCombo57
/-! Independent extension of both blocks.  A cut does not disturb any
crossing list up to and including its right endpoint. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace Goldbach18.Seed57
open Seed54 Seed55 Seed56 Rise56 Cross49 Finset
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q a b n d u v : ℕ}
  {x y : A k} {L : Logs k} {i j : ℤ} {c : Zone}

structure Transfer (M : Machine k) (o z : Fin k) (p q a b n : ℕ)
    (x y : A k) (L : Logs k) : Prop where
  valid : Valid M o z
  hp : 1 ≤ p
  hq : 2 ≤ q
  ha : 1 ≤ a
  hb : 2 ≤ b
  sum : p+q=a+b
  walk : Walk M x y n L
  head : x.p=0
  inp : Seed55.view x=pair o p q
  out : Seed55.view y=pair o a b

def Left (p a b : ℕ) (y : A k) (L : Logs k) : Repeats := fun i j =>
  0 < i ∧ i < j ∧ j ≤ (p:ℤ)+1 ∧ L i=L j ∧ region y a b i=region y a b j

def Right (p q a b : ℕ) (y : A k) (L : Logs k) : Repeats := fun i j =>
  (p:ℤ)+2 ≤ i ∧ i < j ∧ j ≤ (p:ℤ)+q+3 ∧ L i=L j ∧ region y a b i=region y a b j

variable (h : Transfer M o z p q a b n x y L)
include h in
lemma Transfer.front (m : Left p a b y L i j) :
    y.p < i ∧ j ≤ y.p+a+1 := by
  obtain ⟨l,t,r,e,f⟩ := m
  have reg := same_region f
  have pump := cheap h.walk h.head h.inp h.out l t r reg e
  rw [left_zone h.valid h.hp h.hq h.ha h.hb h.sum (by omega) pump] at reg
  exact reg

include h in
lemma Transfer.back (m : Right p q a b y L i j) :
    y.p+a+2 ≤ i ∧ j ≤ y.p+a+b+3 := by
  obtain ⟨l,t,r,e,f⟩ := m
  have reg := same_region f
  have recd : Record M o p q a b (region y a b i) i j :=
    ⟨x,y,n,L,h.walk,h.head,h.inp,h.out,e,reg⟩
  rw [(recd.family h.valid h.hp h.hq h.hb h.sum l t r).1] at reg
  exact reg

lemma splice_all (g : Walk M x y n L) (p0 : x.p=0) (lo : 0 < i)
    (lt : i < j) (eq : L i=L j) :
    ∃ n' L', Walk M (cut x i j) (cut y i j) n' L' ∧ ∀ t ≤ j, L' t=L t := by
  have l : side (offset x j).p = true := by simp [offset,side,p0];omega
  have m : side (offset x i).p = true := by simp [offset,side,p0];omega
  obtain ⟨_,t,path⟩ := fuseAux (n+n) (g.shift j) (g.shift i) l m
    (by simp [eq]) le_rfl
  refine ⟨t,_,path.shift (-j),?_⟩
  intro t lt
  simp only [blend,side,decide_eq_true_eq]
  rw [ite_eq_left (by omega)]
  simp

def Through (M : Machine k) (o : Fin k) (p q a b : ℕ)
    (Y : ℤ) (L : Logs k) (j : ℤ) (u v : ℕ) :=
  ∃ x' y' n' L', Walk M x' y' n' L' ∧ x'.p=0 ∧ y'.p=Y ∧
    Seed55.view x'=pair o (p+u) (q+v) ∧ Seed55.view y'=pair o (a+u) (b+v) ∧
    ∀ t ≤ j, L' t=L t

variable {Y : ℤ}

lemma Through.weaken (m : Through M o p q a b Y L j u v) (le : i ≤ j) :
    Through M o p q a b Y L i u v := by
  obtain ⟨_,_,_,_,e,f,g,s,t,o⟩ := m
  exact ⟨_,_,_,_,e,f,g,s,t,fun k l => o _ (l.trans le)⟩

include h in
lemma Transfer.right (m : Right p q a b y L i j)
    (r : Through M o p q a b y.p L j 0 v) :
    Through M o p q a b y.p L j 0 (v+(j-i).toNat) := by
  obtain ⟨lo,hi⟩ := h.back m
  obtain ⟨l,t,d,eq,_⟩ := m
  obtain ⟨X,Y,_,F,e,f,g,s,u,logs⟩ := r
  have same : F i=F j := by rw [logs i t.le,logs j le_rfl,eq]
  obtain ⟨_,_,path,pres⟩ := splice_all e f (by omega) t same
  have ix : In .back X (p+0) (q+v) i j := ⟨by omega,by omega⟩
  have iy : In .back Y (a+0) (b+v) i j := ⟨by omega,by omega⟩
  refine ⟨cut X i j,cut Y i j,_,_,path,?_,?_,?_,?_,fun z lz => (pres z lz).trans (logs z lz)⟩
  · rw [cut_pos,f,ite_eq_left (by omega)]
  · rw [cut_pos,g,ite_eq_left (by omega)]
  · simpa only [Seed56.front,Seed56.back,reduceCtorEq,↓reduceIte,Nat.add_zero,Nat.add_assoc] using cut_pair s ix t
  · simpa only [Seed56.front,Seed56.back,reduceCtorEq,↓reduceIte,Nat.add_zero,Nat.add_assoc] using cut_pair u iy t

include h in
lemma Transfer.left (m : Left p a b y L i j)
    (r : Through M o p q a b y.p L j u v) :
    Through M o p q a b y.p L j (u+(j-i).toNat) v := by
  obtain ⟨lo,hi⟩ := h.front m
  obtain ⟨l,t,d,eq,_⟩ := m
  obtain ⟨X,Y,_,F,e,f,g,s,u',logs⟩ := r
  have same : F i=F j := by rw [logs i t.le,logs j le_rfl,eq]
  obtain ⟨_,_,path,pres⟩ := splice_all e f l t same
  have ix : In .front X (p+u) (q+v) i j := ⟨by omega,by omega⟩
  have iy : In .front Y (a+u) (b+v) i j := ⟨by omega,by omega⟩
  refine ⟨cut X i j,cut Y i j,_,_,path,?_,?_,?_,?_,fun z lz => (pres z lz).trans (logs z lz)⟩
  · rw [cut_pos,f,ite_eq_left (by omega)]
  · rw [cut_pos,g,ite_eq_left (by omega)]
  · simpa only [Seed56.front,Seed56.back,reduceCtorEq,↓reduceIte,Nat.add_zero,Nat.add_assoc] using cut_pair s ix t
  · simpa only [Seed56.front,Seed56.back,reduceCtorEq,↓reduceIte,Nat.add_zero,Nat.add_assoc] using cut_pair u' iy t

include h in
theorem Transfer.extend (l : Combo (Left p a b y L) u) (r : Combo (Right p q a b y L) v) :
    ∃ t, run M (pair o (p+u) (q+v)) t = some (pair o (a+u) (b+v)) := by
  have one : Through M o p q a b y.p L (p+1) 0 v := by
    apply r.fold (fun j m => Through M o p q a b y.p L j 0 m)
    · intro j
      exact ⟨x,y,n,L,h.walk,h.head,rfl,h.inp,h.out,fun _ _ => rfl⟩
    · exact fun _ _ _ le r => r.weaken le
    · exact fun _ _ _ m => h.right m
    · rintro i j ⟨a,b,_⟩
      omega
  have two : Through M o p q a b y.p L (min 0 (p+1)) u v := by
    apply l.fold (fun j m => Through M o p q a b y.p L (min j (p+1)) m v)
      (B₀:=0)
    · exact fun _ => one.weaken (min_le_right _ _)
    · exact fun _ _ _ le r => r.weaken (min_le_min_right _ le)
    · intro i j m f
      rw [min_eq_left f.2.2.1]
      exact h.left f
    · rintro i j ⟨a,b,_⟩
      omega
  obtain ⟨_,_,t,_,g,_,_,s,u',_⟩ := two
  exact ⟨t,by rw [←s,←u'];exact g.run_eq⟩

end Goldbach18.Seed57
#print axioms Goldbach18.Seed57.Transfer.extend

