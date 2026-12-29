import RungData
/-! A small multiplier certificate for each prime, and one proper
divisor for at least one side of every rejected pair. -/
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 6500
namespace TM17.Rung
variable {n p a x y d : ℕ}

theorem multiple : ∀ i : Fin 231, mult%(i.val+2)=0 := by decide +kernel

theorem primeSound (h : primeB n x=true) : n.Prime := by
  unfold primeB at h
  split at h
  · exact of_decide_eq_true h
  rename_i big
  rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨by omega,?_⟩
  intro d lo hi div
  have sq : n.sqrt<233 := Nat.sqrt_lt.mpr (by omega)
  have z := multiple ⟨d-2, by omega⟩
  change mult%(d-2+2)=0 at z
  rw [Nat.sub_add_cancel lo] at z
  have a : d∣mult := Nat.dvd_of_mod_eq_zero z
  have b : d∣mult*x%n := (Nat.dvd_mod_iff div).mpr (dvd_mul_of_dvd_left a _)
  rw [h.2,Nat.dvd_one] at b
  omega

theorem compositeSound (h : compositeB n d=true) : ¬n.Prime := by
  simp only [compositeB,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  intro pr
  exact (Nat.prime_def_lt'.mp pr).2 d (by omega) (by omega) (Nat.dvd_of_mod_eq_zero h.2)

theorem rejectSound (h : rejectB n a=true) : ¬(a.Prime ∧ (n-a).Prime) := by
  simp only [rejectB,Bool.or_eq_true] at h
  rintro ⟨l,r⟩
  rcases h with h|h
  · exact compositeSound h l
  exact compositeSound h r

theorem validSound (h : validB n p a x y=true) : Best n p a := by
  simp only [validB,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨le,hi⟩,l⟩,r⟩,cut⟩ := h
  refine ⟨⟨le,by omega,primeSound l,primeSound r⟩,?_⟩
  rintro b ⟨cap,_,u,v⟩
  by_contra larger
  have e := cut (b-a-1) (List.mem_range.mpr (by omega))
  rw [show a+1+(b-a-1)=b by omega] at e
  exact rejectSound e ⟨u,v⟩

theorem rowBest {i : ℕ} (lim : i<1024) :
    Best (51206+2*i) (sol i-1) (sol (i+1)) := by
  apply validSound (x:=invL i) (y:=invR i)
  rcases (show i<256 ∨ (256≤i ∧ i<512) ∨ (512≤i ∧ i<768) ∨ (768≤i ∧ i<1024)
      by omega) with a|a|a|a
  · exact allOK0 ⟨i,a⟩
  · have h := allOK1 ⟨i-256,by omega⟩
    simp only [Nat.sub_add_cancel a.1] at h
    exact h
  · have h := allOK2 ⟨i-512,by omega⟩
    simp only [Nat.sub_add_cancel a.1] at h
    exact h
  have h := allOK3 ⟨i-768,by omega⟩
  simp only [Nat.sub_add_cancel a.1] at h
  exact h

theorem finalMiss : ∀ a, ¬Good 53254 18 a := by
  have checked : ∀ a : Fin 17, rejectB 53254 (a.val+2)=true := by decide +kernel
  rintro a ⟨le,_,u,v⟩
  have lt := u.two_le
  have h := checked ⟨a-2,by omega⟩
  change rejectB 53254 (a-2+2)=true at h
  rw [Nat.sub_add_cancel lt] at h
  exact rejectSound h ⟨u,v⟩

theorem longestAt (k i : ℕ) (eq : i+k=1024) :
    Longest (51206+2*i) (sol i-1) k := by
  induction k generalizing i with
  | zero =>
    rw [show i=1024 by omega,show sol 1024=19 by decide +kernel]
    exact Longest.zero finalMiss
  | succ k ih =>
    have h := ih (i+1) (by omega)
    rw [show 51206+2*(i+1)=51206+2*i+2 by omega] at h
    exact h.add (rowBest (by omega))

theorem maximum : Longest 51206 51204 1024 := by
  have h := longestAt 1024 0 rfl
  rw [show sol 0=51205 by decide +kernel] at h
  exact h

end TM17.Rung
#print axioms TM17.Rung.primeSound
#print axioms TM17.Rung.validSound
#print axioms TM17.Rung.rowBest
#print axioms TM17.Rung.maximum
