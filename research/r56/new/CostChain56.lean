import CostUnique56
/-! A closed time formula for any number of successive ordinary updates.
The extra term counts precisely the times spent probing the second block. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Goldbach18.Port56.Clock
variable {f : Plug} (c : Clock f) {p q k t : ℕ}

def Avoid (p q k : ℕ) : Prop :=
  ∀ i, i<k → ¬(c.passes (p-i) ∧ c.passes (q+i))

def extra (p q i : ℕ) :=
  if c.take (c.slot (p-i-2)) then 2*(q+i)+4 else 0

def cost (p q k : ℕ) :=
  2*k*(2*p-k+6) + ∑ i ∈ Finset.range k, c.extra p q i

lemma added (h : k<p) :
    c.cost p q (k+1) = c.cost p q k+(4*(p-k)+10+c.extra p q k) := by
  unfold cost
  rw [Finset.sum_range_succ]
  have e : 2*(k+1)*(2*p-(k+1)+6) = 2*k*(2*p-k+6)+(4*(p-k)+10) := by
    obtain ⟨a,e⟩ : ∃ a,p=a+k+1 := ⟨p-k-1,by omega⟩
    rw [e,show 2*(a+k+1)-(k+1)=2*a+k+1 by omega,
      show 2*(a+k+1)-k=2*a+k+2 by omega,show a+k+1-k=a+1 by omega]
    ring
  rw [e]
  omega

lemma chain (h : k<p) (j : 2≤q) (e : c.Avoid p q k) :
    run (board f) (pair 14 p q) (c.cost p q k)=some (pair 14 (p-k) (q+k)) := by
  induction k with
  | zero =>
    rw [show c.cost p q 0=0 by simp [cost]]
    rfl
  | succ k ih =>
    have a : 2≤p-k := by omega
    have b : 2≤q+k := by omega
    have d := e k (by omega)
    have r := ih (by omega) (fun i hi => e i (by omega))
    rw [c.added (by omega),run_add,r,show p-(k+1)=p-k-1 by omega,show q+(k+1)=q+k+1 by omega]
    change run (board f) (pair 14 (p-k) (q+k)) (4*(p-k)+10+c.extra p q k)=_
    unfold extra
    by_cases y : c.passes (p-k)
    · rw [ite_eq_left (show c.take (c.slot (p-k-2))=true from y),
        show 4*(p-k)+10+(2*(q+k)+4)=4*(p-k)+2*(q+k)+14 by omega]
      exact c.second a b y (fun v => d ⟨y,v⟩)
    rw [ite_eq_right (show ¬c.take (c.slot (p-k-2))=true from y)]
    exact c.first a b y

theorem chain_iff (h : k<p) (j : 2≤q) (e : c.Avoid p q k) :
    run (board f) (pair 14 p q) t=some (pair 14 (p-k) (q+k)) ↔ t=c.cost p q k :=
  c.asTest.progress.at_time (by omega) j (c.chain h j e)

theorem hit_iff (h : k+1<p) (j : 2≤q) (e : c.Avoid p q k)
    (hit : c.passes (p-k) ∧ c.passes (q+k)) :
    run (board f) (pair 14 p q) t=some (pair 14 (p+q) 2) ↔
      t=c.cost p q k+(4*(p+q)+20) := by
  apply c.asTest.progress.at_time (by omega) j
  rw [run_add,c.chain (by omega) j e]
  have h' := c.merge (p:=p-k) (q:=q+k) (by omega) (by omega) hit.1 hit.2
  rw [show p-k+(q+k)=p+q by omega] at h'
  exact h'

theorem stop_iff (h : 1≤p) (j : 2≤q) (e : c.Avoid p q (p-1)) :
    run (board f) (pair 14 p q) t=some (output 17 (p+q)) ↔
      t=c.cost p q (p-1)+6 := by
  apply c.asTest.progress.at_time h j
  rw [run_add,c.chain (by omega) j e,show p-(p-1)=1 by omega]
  have s := unit f (q+(p-1))
  rw [show q+(p-1)+1=p+q by omega] at s
  exact s

theorem exit (h : 1≤p) (j : 2≤q) :
    (c.Avoid p q (p-1) ∧
      run (board f) (pair 14 p q) (c.cost p q (p-1)+6)=some (output 17 (p+q))) ∨
    (∃ k, k+1<p ∧ c.Avoid p q k ∧ c.passes (p-k) ∧ c.passes (q+k) ∧
      run (board f) (pair 14 p q) (c.cost p q k+(4*(p+q)+20))=some (pair 14 (p+q) 2)) := by
  classical
  by_cases skip : c.Avoid p q (p-1)
  · exact .inl ⟨skip,(c.stop_iff h j skip).mpr rfl⟩
  unfold Avoid at skip
  push Not at skip
  let k := Nat.find skip
  have v : k < p-1 ∧ c.passes (p-k) ∧ c.passes (q+k) := Nat.find_spec skip
  have no : c.Avoid p q k := by
    intro i l x
    have low : i < p-1 := l.trans v.1
    exact Nat.find_min skip l ⟨low,x⟩
  exact .inr ⟨k,by omega,no,v.2.1,v.2.2,(c.hit_iff (by omega) j no v.2).mpr rfl⟩

end Goldbach18.Port56.Clock
#print axioms Goldbach18.Port56.Clock.chain_iff
#print axioms Goldbach18.Port56.Clock.hit_iff
#print axioms Goldbach18.Port56.Clock.stop_iff
#print axioms Goldbach18.Port56.Clock.exit
