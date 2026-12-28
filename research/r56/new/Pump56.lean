import Reader56
/-! Exclusion of all finite readers. The exact first possible miss
for seven read controls is obtained from eight distinguishable prefixes. -/
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Goldbach18.Port56.Reader
variable {k : ℕ} {f : Plug}

lemma collision (d : Reader f k) : ∃ i j, i<j ∧ j≤k ∧ d.slot i=d.slot j := by
  let h : Fin (k+1) → Fin k := fun i => d.slot i.val
  have t : ¬Function.Injective h := by
    intro u
    have := Fintype.card_le_of_injective h u
    simp at this
  unfold Function.Injective at t
  push Not at t
  obtain ⟨i,j,e,n⟩ := t
  rcases lt_or_gt_of_ne n with v|v
  · exact ⟨i.val,j.val,v,Nat.lt_succ_iff.mp j.isLt,e⟩
  exact ⟨j.val,i.val,v,Nat.lt_succ_iff.mp i.isLt,e.symm⟩

lemma repeat_at (d : Reader f k) {i j : ℕ} (h : d.slot i=d.slot j)
    (lt : i<j) {a : ℕ} (ha : i≤a) (m : ℕ) :
    d.slot a=d.slot (a+m*(j-i)) := by
  induction m with
  | zero => simp
  | succ n ih =>
    let p := a+n*(j-i)
    have e : d.slot p=d.slot (p+(j-i)) := by
      have x := d.congr i j h (p-i)
      have b : i≤p := by unfold p;omega
      rwa [show i+(p-i)=p by omega,show j+(p-i)=p+(j-i) by omega] at x
    rw [Nat.succ_mul,←Nat.add_assoc]
    exact ih.trans e

/-- Even restricting attention to q beyond any fixed bound is insufficient. -/
theorem unbounded_miss (d : Reader f k) (lo : ℕ) :
    ∃ q, lo≤q ∧ 2≤q ∧ ¬RightAtTwo f q := by
  obtain ⟨i,j,lt,_,e⟩ := d.collision
  obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (lo+i+2)
  by_cases first : RightAtTwo f p
  · let q := p + p*(j-i)
    have le : p≤q := Nat.le_add_right _ _
    refine ⟨q,by omega,by omega,?_⟩
    intro second
    have chosen := ((d.test.exact (q:=p) (by omega)).mp first).mpr prime
    have copy : d.language q := by
      unfold language
      rw [show q-2=p-2+p*(j-i) by unfold q;omega,
        ← d.repeat_at e lt (a:=p-2) (by omega) p]
      exact chosen.2
    have hq := ((d.test.exact (q:=q) (by omega)).mp second).mp ⟨chosen.1,copy⟩
    have divides : p ∣ q := ⟨1+(j-i),by unfold q;ring⟩
    have strict : p<q := Nat.lt_add_of_pos_right (Nat.mul_pos (by omega) (by omega))
    have := (Nat.dvd_prime hq).mp divides
    omega
  exact ⟨p,by omega,by omega,first⟩

theorem forbidden (d : Reader f k) : ¬pairRules (board f) 14 := by
  intro w
  obtain ⟨q,_,hq,bad⟩ := d.unbounded_miss 2
  have u := w 2 q le_rfl hq
  exact bad ⟨fun t => u.1 ⟨Nat.prime_two,t⟩,fun t => u.2 (fun x => t x.2)⟩

lemma signatures : ∀ i j : Fin 8, i<j → ∃ t : Fin 6,
    j.val+t.val+2≤11 ∧ ¬((i.val+t.val+2).Prime ↔ (j.val+t.val+2).Prime) := by
  decide +kernel

theorem at_most_eleven (d : Reader f k) (h : k≤7) :
    ∃ q, 2≤q ∧ q≤11 ∧ ¬RightAtTwo f q := by
  by_contra! w
  obtain ⟨i,j,lt,u,e⟩ := d.collision
  obtain ⟨t,m,bad⟩ := signatures ⟨i,by omega⟩ ⟨j,by omega⟩ lt
  change j+t.val+2≤11 at m
  exact bad (d.distinguish 11 w i j e t (by omega) m)

end Goldbach18.Port56.Reader
#print axioms Goldbach18.Port56.Reader.unbounded_miss
#print axioms Goldbach18.Port56.Reader.forbidden
#print axioms Goldbach18.Port56.Reader.at_most_eleven
