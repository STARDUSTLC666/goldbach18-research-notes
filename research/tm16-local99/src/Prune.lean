import Starts
/-! An exact upper bound on any halt caused by erasing entries.
The underlying state may be chosen arbitrarily before erasure. -/
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 12000
namespace TM16.Bridge
open ZeroStart S

theorem revisit (s : S) (t : ℕ) {y : Frame} (e : iter step (startAt s) t=some y) :
    ∃ j, j<166 ∧ ∃ x, iter step (startAt s) j=some x ∧ x.1=y.1 ∧ x.2 0=y.2 0 := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases lt : t<166
    · exact ⟨t,lt,y,e,rfl,rfl⟩
    by_cases sel : s=D ∨ s=O ∨ s=M ∨ s=B
    · exact covered s _ _ sel
    obtain ⟨k,h⟩ : ∃ k, t=7+k := ⟨t-7,by omega⟩
    rw [h,iter_add] at e
    by_cases alt : s=P
    · subst s
      rw [cycleP,Option.bind_some] at e
      exact ih k (by omega) e
    obtain ⟨z,run,a⟩ := after7 s (fun d => sel (.inl d)) (fun o => sel (.inr (.inl o)))
      (fun m => sel (.inr (.inr (.inl m)))) (fun b => sel (.inr (.inr (.inr b)))) alt
    obtain ⟨w,r,v,f⟩ := drift a k
    rw [←atStart,iterView,run,Option.map_some,Option.bind_some,iterView,r] at e
    have same := Option.some.inj e
    refine ⟨7,by decide,view z,?_,?_,?_⟩
    · rw [←atStart,iterView,run];rfl
    · rw [←same];exact v.symm
    · rw [←same]
      change z.fore.getD 0 false=w.fore.getD 0 false
      rw [a.2,f]

def erase (c : S → Bool → Bool) (x : Frame) :=
  if c x.1 (x.2 0) then none else step x

theorem prefixLive (c : S → Bool → Bool) (x y : Frame) (t : ℕ)
    (e : iter (erase c) x t=some y) :
    iter step x t=some y ∧ ∀ j, j<t → ∀ z, iter step x j=some z → c z.1 (z.2 0)=false := by
  induction t generalizing y with
  | zero => exact ⟨e,fun _ h => by omega⟩
  | succ t ih =>
    change (iter (erase c) x t).bind (erase c)=some y at e
    obtain ⟨w,a,b⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨u,v⟩ := ih _ a
    unfold erase at b
    split at b
    · contradiction
    next no =>
      refine ⟨Option.bind_eq_some_iff.mpr ⟨w,u,b⟩,?_⟩
      intro j lt z r
      by_cases le : j<t
      · exact v j le z r
      rw [show j=t by omega,u] at r
      rw [←Option.some.inj r]
      exact Bool.eq_false_iff.mpr no

theorem early (c : S → Bool → Bool) (s : S) (t : ℕ)
    (e : Stops (erase c) (startAt s) t) : t<166 := by
  obtain ⟨z,e,f⟩ := e
  obtain ⟨path,ok⟩ := prefixLive _ _ _ _ e
  obtain ⟨j,lt,x,h,a,b⟩ := revisit s t path
  by_contra! late
  have old := ok j (by omega) x h
  rw [a,b] at old
  unfold erase at f
  rw [old] at f
  exact live z f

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

theorem large {n : ℕ} (h : BadEven n) : 892 < n := by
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

/-- No choice of starting state or deletion set can give a halt that
satisfies the official numerical condition. -/
theorem barrier (c : S → Bool → Bool) (s : S)
    (timing : ∀ t, Stops (erase c) (startAt s) t → ∃ n, BadEven n ∧ n ≤ 2*t+4) :
    ¬∃ t, Stops (erase c) (startAt s) t := by
  rintro ⟨t,h⟩
  have le := early c s t h
  obtain ⟨n,b,v⟩ := timing t h
  have hi := large b
  omega
end TM16.Bridge
#print axioms TM16.Bridge.early
#print axioms TM16.Bridge.barrier
