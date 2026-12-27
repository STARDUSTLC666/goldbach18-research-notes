import TickNear
/-! Even a failed layer is covered up to its unit endpoint. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace New18.Tick
variable {p q k m s t : ℕ}

theorem pair_mark (p q : ℕ) : Mark (pair p q) := ⟨0,by decide,rfl⟩

theorem layer_near (hp : 1≤p) (hq : 2≤q) :
    Near (pair p q) (layer p q) (6*(p+q)+22) := by
  induction p generalizing q with
  | zero => omega
  | succ p ih =>
    cases p with
    | zero => exact shallow (by rw [layer]; omega) _
    | succ p =>
      have a := turn_near (by omega : 2≤p+2) hq
      have b := turn_time (by omega : 2≤p+2) hq
      rw [layer]
      split
      · rw [Nat.add_zero];exact a
      rename_i h
      rw [ite_eq_right h,show p+2-1=p+1 by omega] at b
      have r := ih (q:=q+1) (by omega) (by omega)
      rw [show p+1+(q+1)=p+2+q by omega] at r
      exact a.thenAt b (pair_mark _ _) r

lemma mark_hit (a : Mark (run step blank s)) :
    ∃ t, s ≤ t ∧ t ≤ s+2 ∧ bit t=false := by
  obtain ⟨j,z,v⟩ := a
  exact ⟨s+j,by omega,by omega,by rw [bit,full_run,run_add]; exact v⟩

theorem near_zero (h : Prior k) (l : schedule k ≤ t) (u : t < schedule (k+1)) :
    ∃ y, t≤y ∧ y≤t+12*k+48 ∧ bit y=false := by
  have e : run step blank (schedule k) = pair (2*k+2) 2 := arrive h
  rw [schedule,width] at u
  obtain ⟨j,a,b,c⟩ := layer_near (by omega : 1 ≤ 2*k+2)
    (by decide : 2≤2) (t-schedule k) (by omega)
  have z : Mark (run step blank (schedule k+j)) := by
    rw [run_add,e]
    rcases c with c|c
    · rw [c]
      by_cases g : Represents (2*k+4)
      · have f := succeeded g
        unfold At width at f
        rw [f]
        exact pair_mark _ _
      have f := failed g
      unfold At width at f
      rw [f]
      exact pair_mark _ _
    exact c
  obtain ⟨y,f,g,v⟩ := mark_hit z
  exact ⟨y,by omega,by omega,v⟩

def flash (t m : ℕ) : Prop := ∃ y, t≤y ∧ y≤t+14*m+48 ∧ bit y=false

lemma root_bound (ho : 2*k^4 ≤ 3*t) (u : t ≤ m^4) : 12*k ≤ 14*m := by
  by_contra! bad
  have v := (Nat.pow_lt_pow_iff_left (by decide : (4:ℕ) ≠ 0)).mpr bad
  linarith only [v,ho,u,Nat.zero_le (m^4)]

theorem flash_iff (lo : 26≤t) (hi : t≤m^4) :
    flash t m ↔ ∀ j, t<j → run fullStep fullBlank t ≠ run fullStep fullBlank j := by
  constructor
  · rintro ⟨y,b,_,g⟩ j lt e
    obtain ⟨r,f,a,_⟩ := (collision_iff lt).mp e
    rw [from_unit (at_bad f) (a.trans_le b)] at g
    contradiction
  intro no
  obtain ⟨k,l,u⟩ := active lo
  by_cases h : Prior k
  · have z := root_bound ((lower_schedule h).trans (Nat.mul_le_mul_left _ l)) hi
    obtain ⟨y,f,g,v⟩ := near_zero h l u
    exact ⟨y,f,by omega,v⟩
  obtain ⟨r,v,f⟩ := bad_before h
  have a : schedule (r+1)≤t := (increasing.monotone v).trans l
  by_cases eq : schedule (r+1)=t
  · refine ⟨t,le_rfl,by omega,?_⟩
    rw [bit,full_run,←eq,at_bad f]
    rfl
  exact False.elim (no (t+2) (by omega)
    ((collision_iff (by omega : t<t+2)).mpr ⟨r,f,by omega,by omega⟩))
end New18.Tick
#print axioms New18.Tick.layer_near
#print axioms New18.Tick.near_zero
#print axioms New18.Tick.flash_iff
