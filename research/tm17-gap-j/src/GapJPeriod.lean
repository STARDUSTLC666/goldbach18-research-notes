import GapJResult
/-! The exact least eventual period is already visible in the control state.
The proof uses four phase samples valid in every round. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000
namespace TM17.Gap.J

def Eventually {α : Type} (f : ℕ → α) (p : ℕ) : Prop :=
  ∃ s, ∀ t, s ≤ t → f t = f (t+p)

namespace Eventually
variable {α : Type} {f : ℕ → α} {p q : ℕ}

theorem mul (h : Eventually f p) (m : ℕ) : Eventually f (p*m) := by
  obtain ⟨s,g⟩ := h
  refine ⟨s,fun t ht => ?_⟩
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact ih.trans (g _ (by omega))

theorem modulo (hp : Eventually f p) (hq : Eventually f q) : Eventually f (q%p) := by
  obtain ⟨s,g⟩ := hp.mul (q/p)
  obtain ⟨u,h⟩ := hq
  refine ⟨max s u,fun t ht => ?_⟩
  have e := g (t+q%p) (by omega)
  rw [Nat.add_assoc,Nat.mod_add_div] at e
  exact (h t (by omega)).trans e.symm

theorem gcd (hp : Eventually f p) (hq : Eventually f q) : Eventually f (p.gcd q) := by
  induction p,q using Nat.gcd.induction with
  | H0 n => rwa [Nat.gcd_zero_left]
  | H1 m n _ ih =>
    rw [Nat.gcd_rec]
    exact ih (hp.modulo hq) hp

end Eventually

def state (t : ℕ) : Option (Fin 17) := (run published (blank 0) t).map Prod.fst

theorem repeats : Eventually state 193526 := by
  refine ⟨threshold 0,fun t ht => ?_⟩
  obtain ⟨x,y,h,g,_,ray⟩ := observation.2.2.1 0 t ht
  unfold state
  rw [h,g]
  exact congrArg some ray.1

private theorem atPhase {d : ℕ} {x : Config 17} (n : ℕ)
    (h : run machine (entry 5 2 (pile n)) d=some x) :
    state (clock n+d)=some (Label.swap 9 x.1) := by
  unfold state
  rw [agreement,fromZero,run_add,path,Option.bind_some,h]
  rfl

private theorem test (x : Bits) :
    Go machine 129 (work 20 2 x [])
      ⟨4,zero 16 (one 4 (false::x)),false,[false,true,true,false]⟩ := by rfl

theorem samples (n : ℕ) :
    state (clock n)=some 1 ∧ state (clock n+2)=some 6 ∧
    state (clock n+7862)=some 4 ∧ state (clock n+104625)=some 1 := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold state
    rw [agreement,clockZero]
    rfl
  · have h : Go machine 2 (work 5 2 (pile n) [])
        ⟨6,zero 2 (one 2 (false::pile n)),false,[false,false,true,true,false]⟩ := by rfl
    exact atPhase n (iterate_sound h)
  · exact atPhase n (append (leg6 _) (iterate_sound (test _)) 7862 rfl)
  · exact atPhase n (leg17 _)

private theorem oddPrime : Nat.Prime 96763 := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨by decide,fun m lo hi => ?_⟩
  have top : Nat.sqrt 96763=311 := by decide +kernel
  have testAll : ∀ i : Fin 312, 2 ≤ i.val → ¬i.val ∣ 96763 := by decide +kernel
  exact testAll ⟨m,by omega⟩ lo

theorem noTwo : ¬Eventually state 2 := by
  rintro ⟨s,h⟩
  have a := h (clock s) (by unfold clock;omega)
  rw [(samples s).1,(samples s).2.1] at a
  exact (by decide : (some 1 : Option (Fin 17))≠some 6) a

theorem noHalf : ¬Eventually state 96763 := by
  rintro ⟨s,h⟩
  have a := h (clock s+7862) (by unfold clock;omega)
  rw [Nat.add_assoc,(samples s).2.2.1,(samples s).2.2.2] at a
  exact (by decide : (some 4 : Option (Fin 17))≠some 1) a

theorem allPeriods (p : ℕ) : Eventually state p ↔ 193526 ∣ p := by
  constructor
  · intro hp
    have g := hp.gcd repeats
    have d : p.gcd 193526 ∣ 2*96763 := Nat.gcd_dvd_right _ _
    obtain ⟨a,b,ha,hb,e⟩ := Nat.dvd_mul.mp d
    have small := Nat.gcd_dvd_left p 193526
    rw [←e] at small g
    rcases (Nat.dvd_prime Nat.prime_two).mp ha with rfl|rfl <;>
      rcases (Nat.dvd_prime oddPrime).mp hb with rfl|rfl
    · exact (noTwo (g.mul 2)).elim
    · exact (noHalf g).elim
    · exact (noTwo g).elim
    · exact small
  · rintro ⟨m,rfl⟩
    exact repeats.mul m

theorem leastPeriod : Eventually state 193526 ∧
    ∀ p : ℕ, 0 < p → Eventually state p → 193526 ≤ p :=
  ⟨repeats,fun p pos h => Nat.le_of_dvd pos ((allPeriods p).mp h)⟩

def RayPeriod (r p : ℕ) : Prop :=
  ∃ s, ∀ t, s ≤ t → ∃ x y, run published (blank 0) t=some x ∧
    run published (blank 0) (t+p)=some y ∧ Ray r x y

theorem allRayPeriods (r p : ℕ) : RayPeriod r p ↔ 193526 ∣ p := by
  constructor
  · rintro ⟨s,h⟩
    refine (allPeriods p).mp ⟨s,fun t ht => ?_⟩
    obtain ⟨x,y,a,b,g⟩ := h t ht
    unfold state
    rw [a,b]
    exact congrArg some g.1
  · rintro ⟨m,rfl⟩
    refine ⟨threshold r,fun t ht => ?_⟩
    induction m with
    | zero =>
      obtain ⟨x,a⟩ := observation.1 t
      exact ⟨x,x,a,by simpa using a,⟨rfl,fun _ _ => rfl⟩⟩
    | succ n ih =>
      obtain ⟨x,y,a,b,g⟩ := ih
      obtain ⟨u,z,c,d,_,h⟩ := observation.2.2.1 r (t+193526*n) (by omega)
      obtain rfl := Option.some.inj (b.symm.trans c)
      rw [Nat.mul_succ,←Nat.add_assoc]
      exact ⟨x,z,a,d,g.1.trans h.1,fun i hi => (g.2 i hi).trans (h.2 i hi)⟩

end TM17.Gap.J
#print axioms TM17.Gap.J.samples
#print axioms TM17.Gap.J.allPeriods
#print axioms TM17.Gap.J.leastPeriod
#print axioms TM17.Gap.J.allRayPeriods

