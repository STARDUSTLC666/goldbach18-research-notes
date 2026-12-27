import Tape
/-!
Orbit intersections of the 18-state, nonhalting table. The seed question
for equal sums comes from #9250, discussioncomment-20559332. We use the
actual R-start machine and its two-state unit cycle throughout.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace New18.Orbit
variable {x y z : Conf} {n m p q a b : ℕ}

def Meet (x y : Conf) := ∃ i j, run step x i = run step y j

theorem Meet.symm (h : Meet x y) : Meet y x := by
  obtain ⟨i,j,e⟩ := h
  exact ⟨j,i,e.symm⟩

theorem Meet.trans (h : Meet x y) (k : Meet y z) : Meet x z := by
  obtain ⟨i,j,e⟩ := h
  obtain ⟨a,b,f⟩ := k
  exact ⟨i+a,b+j,by rw [run_add,e,←run_add,Nat.add_comm j a,run_add step y,
    f,←run_add]⟩

theorem meets (h : Go x y) : Meet x y := by
  obtain ⟨i,e⟩ := h
  exact ⟨i,0,e⟩

def Winning (p q : ℕ) := ∃ u v : ℕ, u.Prime ∧ v.Prime ∧ p+q=u+v ∧ u≤p

theorem represented (w : Winning p q) : Represents (p+q) := by
  obtain ⟨u,v,r,s,t,_⟩ := w
  exact ⟨u,v,r,s,t⟩

theorem win (hq : 2≤q) (w : Winning p q) : Pos (pair p q) (pair (p+q) 2) := by
  obtain ⟨u,v,r,s,t,l⟩ := w
  have h := merge_from ordinary_checked r s (p-u) q (by omega) hq
  rwa [show u+(p-u)=p by omega,←t] at h

abbrev trap (n : ℕ) := pair 1 (n-1)
abbrev top (n : ℕ) := pair (n-2) 2

theorem lose (hp : 1≤p) (hq : 2≤q) (w : ¬Winning p q) :
    Go (pair p q) (trap (p+q)) := by
  induction p generalizing q with
  | zero => omega
  | succ p ih =>
    by_cases h : p=0
    · subst p
      unfold trap
      rw [show (0:ℕ).succ+q-1=q by omega]
      exact stay _
    have bad : ¬(p.succ.Prime ∧ q.Prime) := fun r => w ⟨_,_,r.1,r.2,rfl,le_rfl⟩
    apply chain (weaken (ordinary_checked.1 _ _ (by omega) hq bad))
    rw [Nat.succ_sub_one,show p.succ+q=p+(q+1) by omega]
    apply ih (q:=q+1) (by omega) (by omega)
    rintro ⟨u,v,r,s,t,l⟩
    exact w ⟨u,v,r,s,by omega,by omega⟩

theorem top_lose (hn : 3≤n) (f : ¬Represents n) : Go (top n) (trap n) := by
  have e : n-2+2=n := by omega
  have h := fail_down ordinary_checked (n-2) 2 (by omega) (by decide) (by rwa [e])
  rwa [e] at h

theorem top_win (g : Represents n) : Pos (top n) (top (n+2)) :=
  next_layer ordinary_checked g

theorem trap_unique (hn : 3≤n) (hm : 3≤m) (h : Meet (trap n) (trap m)) : n=m := by
  obtain ⟨i,j,e⟩ := h
  have f : run step (trap n) (i+1) = run step (trap m) (j+1) := congrArg step e
  unfold trap at f
  rcases unit_tail (n-1) i with a|a <;> rcases unit_tail (m-1) j with b|b <;>
    rw [a,b] at f <;> simp [unitM,unitF] at f
  all_goals
    have := congrArg List.length f
    simp [w] at this
    omega

/-- If a fresh layer ever intersects a unit trajectory, that unit's
sum is at least the layer index and has the same parity. No GB hypothesis. -/
theorem top_trap (hn : 3≤n) (hm : 3≤m) (h : Meet (top n) (trap m)) :
    n≤m ∧ n%2=m%2 := by
  obtain ⟨i,j,e⟩ := h
  induction i using Nat.strong_induction_on generalizing n j with
  | ind i ih =>
    by_cases g : Represents n
    · obtain ⟨k,hk,v⟩ := top_win g
      have l : k≤i := by
        by_contra bad
        have f : run step (top n) k = run step (trap m) (j+(k-i)) := by
          rw [run_add step (trap m),←e,←run_add,show i+(k-i)=k by omega]
        rw [v,show j+(k-i)=(j+(k-i)-1)+1 by omega] at f
        unfold trap at f
        rcases unit_tail (m-1) (j+(k-i)-1) with b|b <;> rw [b] at f <;>
          cases congrArg Conf.s f
      have u := ih (i-k) (by omega) (n:=n+2) (by omega) (j:=j)
        (by rw [←v,←run_add,show k+(i-k)=i by omega,e])
      omega
    have z := trap_unique hn hm ((meets (top_lose hn g)).symm.trans ⟨i,j,e⟩)
    omega

theorem pair_trap (hp : 1≤p) (hq : 2≤q) (hm : 3≤m)
    (h : Meet (pair p q) (trap m)) : p+q≤m ∧ (p+q)%2=m%2 ∧
    (Winning p q ↔ p+q<m) := by
  by_cases w : Winning p q
  · have a : Meet (top (p+q+2)) (trap m) := (meets (weaken (win hq w))).symm.trans h
    have v := top_trap (by omega) hm a
    exact ⟨by omega,by omega,iff_of_true w (by omega)⟩
  have z := trap_unique (by omega) hm ((meets (lose hp hq w)).symm.trans h)
  exact ⟨by omega,by omega,iff_of_false w (by omega)⟩

end New18.Orbit
#print axioms New18.Orbit.pair_trap
