import RiseRecord56
/-! Pulling a repeated segment apart does not increase the maximum
number of visits to a boundary. Its spatial support widens additively. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Goldbach18.Rise56
open Seed55 Seed56 Finset
variable {k : ℕ} {M : Machine k} {x y : A k} {L : Logs k} {n A₀ w : ℕ}
  {i j : ℤ}

def Cap (L : Logs k) (A₀ w : ℕ) : Prop :=
  ∀ i : ℤ, (L i).length≤A₀ ∧ (L i≠[] → -(A₀:ℤ) ≤ i ∧ i≤(A₀:ℤ)+w)

theorem initial (h : Walk M x y n L) (u : x.p=0) : Cap L n 0 := by
  have span : ∀ i : ℤ, (L i).length≤n ∧
      (L i≠[] → x.p-n ≤ i ∧ i≤x.p+n) := by
    clear u
    induction h with
    | stop => simp
    | @next a b c t F e _ ih =>
      intro i
      obtain ⟨cost,dist⟩ := ih i
      have := e.distance
      simp only [put]
      split
      · simp only [List.length_cons];omega
      exact ⟨by omega,fun h => by have := dist h;omega⟩
  simpa only [u,zero_sub,zero_add,Nat.cast_zero,add_zero,Cap] using span

theorem covered (h : Walk M x y n L) (s : Finset ℤ)
    (all : ∀ i, L i≠[] → i∈s) : n = ∑ i ∈ s, (L i).length := by
  induction h with
  | stop => simp
  | @next a b c t F e _ ih =>
    have visit := all (max a.p b.p) (by simp [put])
    have sub : ∀ i, F i≠[] → i∈s := by
      intro i hi
      apply all
      simp only [put]
      split <;> simp [hi]
    have eq : (fun i => (put a b F i).length) =
        (fun i => (F i).length + if i=max a.p b.p then 1 else 0) := by
      funext i
      simp only [put]
      split <;> simp
    change t+1 = Finset.sum s (fun i => (put a b F i).length)
    rw [eq,sum_add_distrib,sum_ite_eq',ite_eq_left visit,ih sub]

theorem Cap.cost (cap : Cap L A₀ w) (h : Walk M x y n L) :
    n ≤ (2*A₀+w+1)*A₀ := by
  let s := Icc (-(A₀:ℤ)) ((A₀:ℤ)+w)
  have size : s.card=2*A₀+w+1 := by simp only [s,Int.card_Icc];omega
  rw [covered h s (fun i g => mem_Icc.mpr ((cap i).2 g)),←size]
  exact (sum_le_sum (s:=s) (g:=fun _ => A₀) (fun i _ => (cap i).1)).trans (by simp)

theorem Cap.splice (cap : Cap L A₀ w) (g : Walk M x y n L) (p0 : x.p=0) (lo : 0 < i)
    (lt : i < j) (eq : L i=L j) :
    ∃ n' L', Walk M (cut x i j) (cut y i j) n' L' ∧ L' i=L' j ∧
      Cap L' A₀ (w+(j-i).toNat) := by
  have l : side (offset x j).p = true := by simp [offset,side,p0];omega
  have m : side (offset x i).p = true := by simp [offset,side,p0];omega
  obtain ⟨_,t,path⟩ := fuseAux (n+n) (g.shift j) (g.shift i) l m
    (by simp [eq]) le_rfl
  refine ⟨t,_,path.shift (-j),?_,?_⟩
  · simp only [blend,side,decide_eq_true_eq]
    rw [ite_eq_left (by omega),ite_eq_left (by omega)]
    simpa using eq
  intro b
  simp only [blend,side,decide_eq_true_eq]
  split
  · have h := cap (b+-j+j)
    exact ⟨h.1,fun t => by have := h.2 t;omega⟩
  have h := cap (b+-j+i)
  exact ⟨h.1,fun t => by have := h.2 t;omega⟩

end Goldbach18.Rise56
#print axioms Goldbach18.Rise56.initial
#print axioms Goldbach18.Rise56.Cap.cost
#print axioms Goldbach18.Rise56.Cap.splice
