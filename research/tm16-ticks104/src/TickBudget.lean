import TickDistinct
/-! A slot budget computed from n alone, using residues modulo six. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace TM17.Three.Count.Cells
variable {n p q a b m : ℕ}

theorem primeResidue (hp : Nat.Prime p) :
    p=2 ∨ p=3 ∨ (5≤p ∧ (p%6=1 ∨ p%6=5)) := by
  have e : 2∣p → p=2 := by
    intro d
    rcases hp.eq_one_or_self_of_dvd 2 d with h|h
    · contradiction
    exact h.symm
  have u : 3∣p → p=3 := by
    intro d
    rcases hp.eq_one_or_self_of_dvd 3 d with h|h
    · contradiction
    exact h.symm
  have a := hp.two_le
  omega

def cap (n : ℕ) :=
  if n=4 then 1 else if n%2=1 then 2 else 1+(n-2)/6+(n-4)/6

def index (n p : ℕ) :=
  if n=4 then 1 else if n%2=1 then (if p=2 then 1 else 2) else
    1+(p+1)/6+(p-1)/6

theorem oddPoss (hp : p.Prime) (hq : q.Prime) (e : p+q=n) (odd : n%2=1) :
    p=2 ∨ p=n-2 := by
  have h₁ := primeResidue hp
  have h₂ := primeResidue hq
  omega

theorem evenPoss (hp : p.Prime) (hq : q.Prime) (e : p+q=n) (u : n≠4) (v : n%2≠1) :
    3≤p ∧ p≤n-3 ∧ (p=3 ∨ p%6=1 ∨ p%6=5) := by
  have h₁ := primeResidue hp
  have h₂ := primeResidue hq
  omega

theorem bounded (hp : p.Prime) (hq : q.Prime) (e : p+q=n) :
    1≤index n p ∧ index n p≤cap n := by
  by_cases x : n=4
  · simp [index,cap,x]
  by_cases y : n%2=1
  · simp only [index,cap,ite_eq_right x,ite_eq_left y]
    split <;> omega
  simp only [index,cap,ite_eq_right x,ite_eq_right y]
  have h := (evenPoss hp hq e x y).2.1
  omega

theorem monotone (hp : p.Prime) (hq : q.Prime) (e : p+q=n)
    (ha : a.Prime) (hb : b.Prime) (f : a+b=n) (lt : a<p) :
    index n a<index n p := by
  have x : n≠4 := by have := ha.two_le;have := hq.two_le;omega
  by_cases y : n%2=1
  · have gt := ha.two_le
    have u := oddPoss hp hq e y
    have v := oddPoss ha hb f y
    simp only [index,ite_eq_right x,ite_eq_left y]
    split_ifs <;> omega
  simp only [index,ite_eq_right x,ite_eq_right y]
  have u := (evenPoss hp hq e x y).2.2
  have v := (evenPoss ha hb f x y).1
  omega

theorem fit (xs : List (ℕ×ℕ)) (h : xs.Pairwise (fun x y => y.1<x.1))
    (v : ∀ x∈xs, Nat.Prime x.1 ∧ Nat.Prime x.2 ∧ x.1+x.2=n)
    (le : ∀ x∈xs, index n x.1≤m) : xs.length≤m := by
  induction xs generalizing m with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hp,hq,e⟩ := v x (by simp)
    obtain ⟨head,rest⟩ := List.pairwise_cons.mp h
    have sub := ih (m:=index n x.1-1) rest
      (fun y mem => v y (List.mem_cons_of_mem _ mem)) (by
        intro y mem
        obtain ⟨ha,hb,f⟩ := v y (List.mem_cons_of_mem _ mem)
        have := monotone hp hq e ha hb f (head _ mem)
        omega)
    have step := (bounded hp hq e).1
    have top := le x (by simp)
    rw [List.length_cons]
    omega

theorem fits (hn : 4≤n) : count n ≤ cap n := by
  refine fit (n:=n) (pairs n) (ordered _ _) ?_ ?_
  · rintro ⟨_,_⟩ h
    exact (membership hn).mp h
  rintro ⟨_,_⟩ h
  obtain ⟨hp,hq,e⟩ := (membership hn).mp h
  exact (bounded hp hq e).2

theorem efficient (hn : 4≤n) : ∃! t, atTime n (cap n) t :=
  ⟨_,(clock hn).mpr ⟨fits hn,rfl⟩,fun _ v => ((clock hn).mp v).2⟩

end TM17.Three.Count.Cells
#print axioms TM17.Three.Count.Cells.fits
#print axioms TM17.Three.Count.Cells.efficient
