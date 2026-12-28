import BirthAll
/-! Exact time classification. The finite interval is sufficient because every
halting blank run of this specific family has time at most 655. Adapted from
DualBarrier and the finite certificate of DualRun. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 80000000
namespace TM17.Stride.Birth
open Dual (Slot)
theorem afterStop {M : Machine 17} {x : Config 17} {i j : ℕ}
    (h : Rows.HaltAt M x i) (e : i<j) : run M x j=none := by
  obtain ⟨c,f,g⟩ := h
  rw [show j=i+(1+(j-i-1)) by omega,run_add,f]
  change run M c (1+(j-i-1))=none
  rw [run_add]
  change (step M c).bind _=none
  rw [g]
  rfl

theorem exactClock (o : Slot) (s : Fin 17) (t : ℕ) :
    Rows.HaltAt (board o) (blank s) t ↔ clock o s = some t := by
  have all := total o s
  cases val : clock o s with
  | none =>
    rw [val] at all
    constructor
    · intro h
      obtain ⟨_,f,_⟩ := all (t+1)
      rw [afterStop h (show t<t+1 by omega)] at f
      contradiction
    · exact nofun
  | some n =>
    rw [val] at all
    obtain ⟨x,g,_,last⟩ := all
    have d : Rows.HaltAt (board o) (blank s) n := ⟨x,g.dest,last⟩
    constructor
    · intro h
      rcases lt_trichotomy n t with lt|eq|gt
      · obtain ⟨_,f,_⟩ := h
        rw [afterStop d lt] at f
        contradiction
      · rw [eq]
      · have c := g.dest
        rw [afterStop h gt] at c
        contradiction
    · intro e
      cases e
      exact d

theorem endless (o : Slot) (s : Fin 17) (h : clock o s = none) :
    ∀ t, ∃ y, run (board o) (blank s) t = some y := by
  have a := total o s
  rw [h] at a
  intro t
  obtain ⟨y,g,_⟩ := a t
  exact ⟨y,g⟩


theorem indexBound (o : Slot) : index o < 69 := by
  rcases o with _|⟨w,d,⟨s,h⟩⟩
  · decide
  cases w <;> cases d <;> simp [index] <;> omega

theorem clockBound (o : Slot) (s : Fin 17) {t : ℕ} (stop : clock o s = some t) : t ≤ 655 := by
  have cap : ∀ i : Fin 69, (lookup0 i.val).getD 0 ≤ 650 ∧
      (lookup1 i.val).getD 0 ≤ 650 ∧ (lookup2 i.val).getD 0 ≤ 650 := by decide +kernel
  obtain ⟨c0,c1,c2⟩ := cap ⟨index o,indexBound o⟩
  change (lookup0 (index o)).getD 0 ≤ 650 at c0
  change (lookup1 (index o)).getD 0 ≤ 650 at c1
  change (lookup2 (index o)).getD 0 ≤ 650 at c2
  obtain ⟨s,h⟩ := s
  have e : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=7 ∨ s=8 ∨ s=9 ∨ s=10 ∨ s=11 ∨ s=12 ∨ s=13 ∨ s=14 ∨ s=15 ∨ s=16 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change (lookup2 (index o)).map (4+·)=some t at stop
    obtain ⟨v,a,b⟩ := Option.map_eq_some_iff.mp stop
    rw [a] at c2
    change v≤650 at c2
    omega
  · contradiction
  · contradiction
  · change (lookup0 (index o)).map (2+·)=some t at stop
    obtain ⟨v,a,b⟩ := Option.map_eq_some_iff.mp stop
    rw [a] at c0
    change v≤650 at c0
    omega
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · change (lookup2 (index o)).map (5+·)=some t at stop
    obtain ⟨v,a,b⟩ := Option.map_eq_some_iff.mp stop
    rw [a] at c2
    change v≤650 at c2
    omega
  · change (lookup0 (index o)).map (0+·)=some t at stop
    obtain ⟨v,a,b⟩ := Option.map_eq_some_iff.mp stop
    rw [a] at c0
    change v≤650 at c0
    omega
  · change (lookup1 (index o)).map (3+·)=some t at stop
    obtain ⟨v,a,b⟩ := Option.map_eq_some_iff.mp stop
    rw [a] at c1
    change v≤650 at c1
    omega
  · contradiction
  · contradiction
  · contradiction
  · change (lookup0 (index o)).map (1+·)=some t at stop
    obtain ⟨v,a,b⟩ := Option.map_eq_some_iff.mp stop
    rw [a] at c0
    change v≤650 at c0
    omega
  · change (lookup0 (index o)).map (3+·)=some t at stop
    obtain ⟨v,a,b⟩ := Option.map_eq_some_iff.mp stop
    rw [a] at c0
    change v≤650 at c0
    omega
  · contradiction

theorem attained : Rows.HaltAt (board (some (true,true,15))) (blank 8) 655 :=
  (exactClock _ _ _).mpr rfl

def part (i : ℕ) : ℕ :=
  11750501047006058174593780686075829839660046004234631010267437903199882548458692840856468275517290574124126726278019415584137419025670634874929082557092231098503566753359705234614945656423915270033798696117001219498876926889305565017691660435677431552048647004752612904940375542405874827170161063500149819844571535905968148514307662253952419079328232881007683784993085995942704296845777799131816423194817282064039323030424016426467317396147827338635624842738991159522320674607852651357670191966724913097878631894016536944442785727689149465959398905044979825812704003814288266825026005867143559059849316406840300816550965519133551984988073688849569057719217158506919076252587744010025424995428775656080904546509843421027003619532891427328294654215531765333136872302955295720200298524021315305937537500633127931833607391924581897963506721098539963728939083739996085752597324208747288151359770588541106255639679054364243581319130005694904260336812246014524871090007814508832515396357363025628286419926610132257351957308477639745251222592849148385215952847634095353736515963525812101335059160657384906190262852898889002557686804682347744796331339742893483442687106646171363937657438498857391793696165031612409744697094364614788794041980749462702307175417294750425684752971522415120284235032112437238879816280998118041629436321891391625766571373328427751015513729269457998258681885540738 / (128^i) % 128

def primorial : ℕ := 2*3*5*7*11*13*17*19*23*29*31

def testPrime (n : ℕ) : Bool :=
  if n≤36 then decide (n.Prime)
  else decide (n≤1314) && (n.gcd primorial == 1)

theorem ofTest {n : ℕ} (ok : testPrime n=true) : n.Prime := by
  unfold testPrime at ok
  split at ok
  · exact of_decide_eq_true ok
  rename_i big
  have h := Bool.and_eq_true_iff.mp ok
  have max : n≤1314 := of_decide_eq_true h.1
  have cop : n.gcd primorial=1 := eq_of_beq h.2
  by_contra bad
  have bound : n.minFac < 37 := by
    have small := Nat.minFac_sq_le_self (by omega : 0<n) bad
    rw [pow_two] at small
    by_contra! high
    have := Nat.mul_le_mul high high
    omega
  have factors : ∀ i : Fin 37, i.val.Prime → i.val ∣ primorial := by decide +kernel
  have p := Nat.minFac_prime (by omega : n≠1)
  have d := Nat.dvd_gcd (Nat.minFac_dvd n) (factors ⟨n.minFac,bound⟩ p)
  rw [cop] at d
  have eq := Nat.eq_one_of_dvd_one d
  have := p.two_le
  omega

def valid (i : ℕ) : Bool := testPrime (part i) && testPrime (2*i+4-part i) &&
  decide (part i≤2*i+4)

def bundle : ℕ → Bool
  | 0 => true
  | k+1 => valid k && bundle k

theorem bundle_ok {k : ℕ} (h : bundle k=true) (i : ℕ) (lt : i<k) :
    valid i=true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [bundle] at h
    rcases Bool.and_eq_true_iff.mp h with ⟨a,b⟩
    by_cases e : i=k
    · rwa [e]
    exact ih b (by omega)

theorem small (n : ℕ) (lo : 4≤n) (hi : n≤1314) (ev : n%2=0) : Rows.Has n := by
  have comp : bundle 656=true := by decide +kernel
  let i := (n-4)/2
  have h := bundle_ok comp i (by unfold i;omega)
  unfold valid at h
  rw [show 2*i+4=n by unfold i;omega] at h
  obtain ⟨ab,c⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ab
  have bound : part i≤n := of_decide_eq_true c
  exact ⟨part i,n-part i,ofTest a,ofTest b,by omega⟩

/-- A correct blank solution in this family would already settle every even sum. -/
theorem criterion (o : Slot) (s : Fin 17) :
    Rows.BlankSpec (board o) s ↔ clock o s=none ∧ ¬(∃ n, Rows.Bad n) := by
  constructor
  · intro h
    have no : ¬∃ t, Rows.HaltAt (board o) (blank s) t := by
      rintro ⟨t,g⟩
      obtain ⟨n,b,le⟩ := h.2 _ g
      have bound := clockBound o s ((exactClock _ _ _).mp g)
      obtain ⟨lo,ev,bad⟩ := (Rows.badIff n).mp b
      exact bad (small n lo (by omega) ev)
    refine ⟨?_,fun bad => no (h.1.mpr bad)⟩
    cases a : clock o s with
    | none => rfl
    | some t => exact (no ⟨_,(exactClock o s t).mpr a⟩).elim
  rintro ⟨c,no⟩
  have live (t : ℕ) : ¬Rows.HaltAt (board o) (blank s) t := by rw [exactClock,c];simp
  exact ⟨iff_of_false (fun ⟨t,h⟩ => live t h) no,fun t h => (live t h).elim⟩

end TM17.Stride.Birth
#print axioms TM17.Stride.Birth.noEvenRow
#print axioms TM17.Stride.Birth.total
#print axioms TM17.Stride.Birth.exactClock
#print axioms TM17.Stride.Birth.clockBound
#print axioms TM17.Stride.Birth.attained
#print axioms TM17.Stride.Birth.small
#print axioms TM17.Stride.Birth.criterion
