import Confluence64
/-! Within a descending interval of one row, the time lag has the same
sign as the difference between left coordinates. We accumulate the lower
bound for each mandatory step, including its additional prime term. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace Goldbach18.Rule64
open Cross49 Rise56 Seed54 Patch60

variable {k p q a b n m d : ℕ} {M : Machine k} {o z : Fin k} {x : Config k}

def charge (p q : ℕ) : ℕ :=
  2*p+2 + (if p.Prime then 2*q+2 else 0)

def bill : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 0
  | d+1,p,q => charge p q + bill d (p-1) (q+1)

theorem billBound (e : d+a=p) : d*(p+a+3) ≤ bill d p q := by
  induction d generalizing p q with
  | zero => simp
  | succ d ih =>
    calc
      (d+1)*(p+a+3) = (2*p+2)+d*((p-1)+a+3) := by
        rw [show p=d+a+1 by omega, Nat.add_sub_cancel]
        ring
      _ ≤ charge p q + bill d (p-1) (q+1) :=
        Nat.add_le_add (Nat.le_add_right _ _) (ih (by omega))
      _ = _ := rfl

theorem pay (v : Valid M o z) (hp : d+1≤p) (hq : 2≤q)
    (gap : ∀ i<d, ¬((p-i).Prime ∧ (q+i).Prime)) :
    ∃ t, bill d p q ≤ t ∧ run M (pair o p q) t = some (pair o (p-d) (q+d)) := by
  induction d generalizing p q with
  | zero => exact ⟨0,le_rfl,rfl⟩
  | succ d ih =>
    have bad := gap 0 (by omega)
    rw [Nat.sub_zero,Nat.add_zero] at bad
    obtain ⟨t,h,g⟩ := (v.updates p q (by omega) hq).2 bad
    have paid : charge p q ≤ t := work v (by omega) hq h g
    have tail (i : ℕ) (l : i<d) : ¬((p-1-i).Prime ∧ (q+1+i).Prime) := by
      rw [show p-1-i=p-(i+1) by omega,show q+1+i=q+(i+1) by omega]
      exact gap _ (by omega)
    obtain ⟨u,h',g'⟩ := ih (p:=p-1) (q:=q+1) (by omega) (by omega) tail
    refine ⟨t+u,Nat.add_le_add paid h',?_⟩
    rw [run_add,g,show p-(d+1)=p-1-d by omega,show q+(d+1)=q+1+d by omega]
    exact g'

theorem interval (v : Valid M o z) (hq : 2≤q) (ha : 1≤a) (h : a≤p)
    (e : p+q=a+b) (g : Gap p q a) :
    ∃ t, (p-a)*(p+a+3) ≤ bill (p-a) p q ∧ bill (p-a) p q ≤ t ∧
      run M (pair o p q) t=some (pair o a b) := by
  obtain ⟨t,u,y⟩ := pay (d:=p-a) v (by omega) hq (fun i l => g i (List.mem_range.mpr l))
  rw [show p-(p-a)=a by omega,show q+(p-a)=b by omega] at y
  exact ⟨t,billBound (by omega),u,y⟩

theorem noGap (g : Silent p q) : Gap p q a := by
  rintro i hi ⟨h,w⟩
  have := List.mem_range.mp hi
  apply g (p-i) (List.mem_range.mpr (by omega)) h
  rwa [show p+q-(p-i)=q+i by omega]

/-- Every point in a quiet sweep is reached exactly once, including
the first and last input configurations. -/
theorem sweep (v : Valid M o z) (hq : 2≤q) (ha : 1≤a) (h : a≤p)
    (e : p+q=a+b) (g : Silent p q) :
    ∃! t, run M (pair o p q) t=some (pair o a b) := by
  obtain ⟨t,_,_,y⟩ := interval v hq ha h e (noGap g)
  exact ⟨t,y,fun _ l => unique_time v (by omega) hq l y⟩

/-- If two starts meet, the earlier row position incurs the whole cost
of the compulsory interval before entering the second path. -/
theorem meetingCost (v : Valid M o z) (hq : 2≤q) (ha : 1≤a) (h : a≤p)
    (e : p+q=a+b) (g : Gap p q a)
    (r : run M (pair o p q) n=some x) (s : run M (pair o a b) m=some x) :
    m+bill (p-a) p q ≤ n ∧ run M (pair o p q) (n-m)=some (pair o a b) := by
  obtain ⟨t,_,u,y⟩ := interval v hq ha h e g
  have := sync v (by omega) hq r s y
  exact ⟨by omega,by rwa [show n-m=t by omega]⟩

/-- The common source may be any configuration, not necessarily a pair. -/
theorem visitCost (v : Valid M o z) (hq : 2≤q) (ha : 1≤a) (hb : 2≤b) (h : a≤p)
    (e : p+q=a+b) (g : Gap p q a)
    (r : run M x n=some (pair o p q)) (s : run M x m=some (pair o a b)) :
    n+bill (p-a) p q ≤ m ∧ run M (pair o p q) (m-n)=some (pair o a b) := by
  obtain ⟨t,_,u,y⟩ := interval v hq ha h e g
  have w : run M x (n+t)=some (pair o a b) := by rw [run_add,r];exact y
  have t0 : run M (pair o a b) 0=some (pair o a b) := rfl
  have := lag v ha hb w t0 s t0
  exact ⟨by omega,by rwa [show m-n=t by omega]⟩

lemma billPos (h : a<p) : 0 < bill (p-a) p q :=
  lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) (billBound (a:=a) (by omega))

theorem meetOrder (v : Valid M o z) (hp : 1≤p) (hq : 2≤q) (ha : 1≤a) (hb : 2≤b)
    (e : p+q=a+b) (g : Silent p q)
    (r : run M (pair o p q) n=some x) (s : run M (pair o a b) m=some x) :
    m<n ↔ a<p := by
  constructor
  · intro lt
    by_contra! l
    have h := ((level v hp hq ha hb e).mp ⟨n,m,x,r,s⟩).mp g
    have := (meetingCost v hb hp l e.symm (noGap h) s r).1
    omega
  intro l
  have := (meetingCost v hq ha l.le e (noGap g) r s).1
  have := billPos (q:=q) l
  omega

theorem visitsMerge (r : run M x n=some (pair o p q)) (s : run M x m=some (pair o a b)) :
    Merge M (pair o p q) (pair o a b) := by
  rcases Nat.le_total n m with h|h
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [run_add,r] at s
    exact ⟨t,0,_,s,rfl⟩
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [run_add,s] at r
  exact ⟨0,t,_,rfl,r⟩

theorem visitOrder (v : Valid M o z) (hp : 1≤p) (hq : 2≤q) (ha : 1≤a) (hb : 2≤b)
    (e : p+q=a+b) (g : Silent p q)
    (r : run M x n=some (pair o p q)) (s : run M x m=some (pair o a b)) :
    n < m ↔ a < p := by
  constructor
  · intro lt
    by_contra! l
    have h := ((level v hp hq ha hb e).mp (visitsMerge r s)).mp g
    have := (visitCost v hb hp hq l e.symm (noGap h) s r).1
    omega
  intro l
  have := (visitCost v hq ha hb l.le e (noGap g) r s).1
  have := billPos (q:=q) l
  omega

end Goldbach18.Rule64
#print axioms Goldbach18.Rule64.billBound
#print axioms Goldbach18.Rule64.pay
#print axioms Goldbach18.Rule64.interval
#print axioms Goldbach18.Rule64.noGap
#print axioms Goldbach18.Rule64.sweep
#print axioms Goldbach18.Rule64.meetingCost
#print axioms Goldbach18.Rule64.visitCost
#print axioms Goldbach18.Rule64.billPos
#print axioms Goldbach18.Rule64.meetOrder
#print axioms Goldbach18.Rule64.visitsMerge
#print axioms Goldbach18.Rule64.visitOrder
