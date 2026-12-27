import SparseSlice

/-! Charge each source pair to the least depth at which it ceases to
survive. Only prime layers with a genuine loss can receive a charge. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Gold32
open Finset Gold29 Frontier OddCert
variable {n d u p a : ℕ} {S : Finset ℕ}

noncomputable def active (n d u : ℕ) : Finset ℕ := by
  classical
  exact (Icc (d+1) u).filter fun p => (dropSet n (p-1) p).Nonempty

theorem active_mem : p∈active n d u ↔ d<p ∧ p≤u ∧ (dropSet n (p-1) p).Nonempty := by
  classical
  rw [active,mem_filter,mem_Icc]
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩⟩

private lemma loss_data (ha : a∈dropSet n (p-1) p) :
    p.Prime ∧ p^2+2≤n ∧ (p∣a ∨ p∣n-a) := by
  obtain ⟨_,⟨le,x,y⟩,v⟩ := layer_loss ha
  have := x.1
  have := y.1
  by_cases ax : Rough p a
  · obtain ⟨pr,sq,dv,_⟩ := fail y (fun h => v ⟨le,ax,h⟩)
    exact ⟨pr,by omega,Or.inr dv⟩
  obtain ⟨pr,sq,dv,_⟩ := fail x ax
  exact ⟨pr,by omega,Or.inl dv⟩

theorem active_deep {n d u : ℕ} (p : ℕ) (hp : p ∈ active n d u) :
    d<p ∧ p.Prime ∧ p^2≤n := by
  obtain ⟨lt,_,a,ha⟩ := active_mem.mp hp
  obtain ⟨pr,sq,_⟩ := loss_data ha
  exact ⟨lt,pr,by omega⟩

theorem active_cover {n d u : ℕ} {S : Finset ℕ}
    (l : Frontier.Last n u) (s : Source n d S) (a : ℕ) (ha : a∈S) :
    ∃ p∈active n d u, a∈hits n p S := by
  classical
  obtain ⟨lo,ab,e,c⟩ := s a ha
  have start : a∈stock n d := stock_mem.mpr ⟨ab,by omega,
    ⟨lo,fun q hq le _ => (c q hq le).1⟩,
    ⟨lo.trans ab,fun q hq le _ => (c q hq le).2⟩⟩
  have stop : a∉stock n u := by
    intro h
    obtain ⟨_,_,x,y⟩ := stock_mem.mp h
    exact l.2 ⟨a,n-a,e,x,y⟩
  have ex : ∃ p, a∉stock n p := ⟨u,stop⟩
  let p := Nat.find ex
  have endp : a∉stock n p := Nat.find_spec ex
  have lt : d<p := by
    by_contra! h
    exact endp (stock_antitone n h start)
  have up : p≤u := Nat.find_min' ex stop
  have before : a∈stock n (p-1) := by
    by_contra h
    exact Nat.find_min ex (show p-1<p by omega) h
  have lost : a∈dropSet n (p-1) p := mem_sdiff.mpr ⟨before,endp⟩
  exact ⟨p,active_mem.mpr ⟨lt,up,a,lost⟩,mem_filter.mpr ⟨ha,(loss_data lost).2.2⟩⟩

end Gold32
#print axioms Gold32.active_mem
#print axioms Gold32.active_deep
#print axioms Gold32.active_cover
