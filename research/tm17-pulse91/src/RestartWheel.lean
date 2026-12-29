import RestartCount
/-! A periodic credit with period 210 to bound the loss at a restart.
The correctness argument uses only divisibility by 3, 5 and 7. -/
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 7000
namespace TM17.Restart

def credit (i : ℕ) : ℕ :=
  [2,0,0,2,4,6,4,2,4,2,0,2,0,2,4,2,0,2,4,2,4,2,0,2,0,0,2,0,2,4,2,0,2,4,2,
   4,2,0,0,2,0,2,0,0,2,0,2,4,6,4,6,4,2,4,2,0,2,0,0,0,2,0,0,2,0,2,0,2,4,2,
   0,2,0,2,4,2,0,2,4,2,4,6,4,6,4,2,4,2,4,6,4,2,4,6,4,6,4,2,4,2,0,0,0,2,4][i/2]?.getD 0

def openSlot (i : ℕ) := if i%3≠0 ∧ i%5≠0 ∧ i%7≠0 then 1 else 0

theorem slots : ∀ i : Fin 210, i.val%2=1 →
    credit ((i.val+2)%210)+4*openSlot i.val ≤ credit i.val+2 := by decide +kernel

theorem charge {p : ℕ} (hp : 8≤p) :
    (if p.Prime then 1 else 0) ≤ openSlot (p%210) := by
  split
  · rename_i h
    have a := (Nat.prime_def_lt'.mp h).2 3 (by omega) (by omega)
    have b := (Nat.prime_def_lt'.mp h).2 5 (by omega) (by omega)
    have c := (Nat.prime_def_lt'.mp h).2 7 (by omega) (by omega)
    unfold openSlot
    rw [ite_eq_left (by omega)]
  exact Nat.zero_le _

theorem count_next (p : ℕ) (hp : 1≤p) :
    count (p+2) = count p + (if p.Prime then 1 else 0) := by
  obtain ⟨k,rfl⟩ : ∃ k,p=k+1 := ⟨p-1,by omega⟩
  exact count.eq_4 k

theorem high {p : ℕ} (hp : 87≤p) (odd : p%2=1) :
    4*count p + credit (p%210) ≤ p+1 := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    by_cases eq : p=87
    · subst p;decide +kernel
    let u := p-2
    have h : p=u+2 := by unfold u;omega
    have a := ih u (by omega) (by omega) (by omega)
    have b : credit ((u%210+2)%210)+4*openSlot (u%210) ≤ credit (u%210)+2 :=
      slots ⟨u%210,by omega⟩ (by change u%210%2=1;omega)
    have c := charge (p:=u) (by omega)
    rw [h,count_next u (by omega),show (u+2)%210=(u%210+2)%210 by omega]
    omega

theorem small : ∀ i : Fin 87, i.val%2=1 → 4*count i.val ≤ i.val+7 := by decide +kernel

theorem bound {p : ℕ} (odd : p%2=1) :
    4*count p ≤ p+7 ∧ (87≤p → 4*count p ≤ p+1) := by
  by_cases h : 87≤p
  · have := high h odd
    omega
  exact ⟨small ⟨p,by omega⟩ odd, fun he => (h he).elim⟩

theorem coarse {p : ℕ} (hp : 3≤p) (odd : p%2=1) : 2*count p + 3 ≤ p := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    by_cases eq : p=3
    · subst p;decide
    let u := p-2
    have h : p=u+2 := by unfold u;omega
    have := ih u (by omega) (by omega) (by omega)
    rw [h,count_next u (by omega)]
    split <;> omega

end TM17.Restart
#print axioms TM17.Restart.slots
#print axioms TM17.Restart.high
#print axioms TM17.Restart.bound
#print axioms TM17.Restart.coarse
