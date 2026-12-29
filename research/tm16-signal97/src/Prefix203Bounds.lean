import Prefix203

/-! The halt-time bound in the 16-state public goal, applied to the
listed machines. Cases using an actual small halt are excluded by a
finite Goldbach certificate. For the eight drifting machines the exact
remaining logical condition is stated explicitly. -/

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

namespace TM17.Prefix203

def bad (n : ℕ) :=
  4 ≤ n ∧ Even n ∧ ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p + q ≠ n

def sound (M : Machine 16) :=
  ∀ t : ℕ, HaltAt M t → ∃ n, bad n ∧ n ≤ 2*t+4

def certified (M : Machine 16) :=
  ((∃ t, HaltAt M t) ↔ ∃ n, bad n) ∧ sound M

/-- Packed candidates, one byte for each of the 445 tested even integers. -/
def witness : ℕ := 90894565165170565837142702200710079760946636950632542086342577302868897484912066272640662168352476198244001636056504398443676392425479442124492545403879403912857976536440823835452947396129469469392629326658679725791056983932438887191291919020923445627071112476622134286451772323162936319955949026091289855014139197536458271519767288547563647170773235396952574504010265281069245694547043684432773545569007587181080305387456456020591292805445168325014794615648519922039799017630786892179382234611005220915396142325244771149251360475015891533091992813190470162247794425273099680195250289986412361437123999348391910897853197789464795071879089742543043108111185891310369969974521281781975455539771367508127490892827296557369751527674155133815569326127752256654026209335642420182821030532125395211003887003409839836135026226774839774891291619566201669386185264357627578023729177044333246523819715610278218243539489814234839311293099676908947457784783138782466066575283563843371395214076659749533853197785617242440480309585599144749886948922205820794438308016558946952335786754

def first (k : ℕ) : ℕ := (witness >>> (8*k)) % 256

def checkPrime (n : ℕ) : Bool :=
  decide (2 ≤ n ∧ n ≤ 892) &&
  (List.range 28).all (fun d => (n == d+2) || n % (d+2) != 0)

theorem prime_ok {n : ℕ} (h : checkPrime n) : n.Prime := by
  simp only [checkPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h
  obtain ⟨⟨lo,hi⟩,test⟩ := h
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨lo, ?_⟩
  intro d hd dl div
  have ds := Nat.le_sqrt.mp dl
  have bound : d < 30 := by
    by_contra ge
    have b := Nat.mul_le_mul (show 30 ≤ d by omega) (show 30 ≤ d by omega)
    omega
  have a := test (d-2) (by omega)
  rw [show d-2+2=d by omega] at a
  rcases a with rfl|e
  · have b := Nat.mul_le_mul_right n lo
    omega
  · exact e (Nat.mod_eq_zero_of_dvd div)

theorem smallPairs : ∀ k : Fin 445,
    (checkPrime (first k.val) && checkPrime (2*k.val+4-first k.val)) = true := by
  decide +kernel

theorem large {n : ℕ} (h : bad n) : 892 < n := by
  rcases h with ⟨lo,⟨a,rfl⟩,no⟩
  by_contra le
  have v := smallPairs ⟨a-2,by omega⟩
  rw [Bool.and_eq_true] at v
  have hp := prime_ok v.1
  have hq := prime_ok v.2
  change (first (a-2)).Prime at hp
  change (2*(a-2)+4-first (a-2)).Prime at hq
  rw [show 2*(a-2)+4=a+a by omega] at hq
  have := hq.two_le
  exact no _ _ hp hq (by omega)

theorem latest : ∀ i : Fin 24, (stopTime i).getD 0 ≤ 444 := by decide +kernel

theorem sound_iff (i : Fin 24) : sound (machine i) ↔ stopTime i = none := by
  constructor
  · intro valid
    cases e : stopTime i with
    | none => rfl
    | some t =>
      have l := latest i
      rw [e] at l
      change t ≤ 444 at l
      obtain ⟨n,b,h⟩ := valid t (finish e)
      have := large b
      omega
  · intro h t halt
    rw [exactStop, h] at halt
    contradiction

theorem criterion (i : Fin 24) :
    certified (machine i) ↔ stopTime i = none ∧ ¬ ∃ n, bad n := by
  refine ⟨fun h => ?_, fun ⟨z,ok⟩ => ?_⟩
  · have z := (sound_iff i).mp h.2
    refine ⟨z, fun counter => ?_⟩
    obtain ⟨t,halt⟩ := h.1.mpr counter
    rw [exactStop,z] at halt
    contradiction
  · refine ⟨⟨fun ⟨t,ht⟩ => ?_, fun c => False.elim (ok c)⟩, (sound_iff i).mpr z⟩
    rw [exactStop,z] at ht
    contradiction

end TM17.Prefix203
#print axioms TM17.Prefix203.sound_iff
#print axioms TM17.Prefix203.criterion
