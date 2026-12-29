import OverlapOrbit
/-!
Complete characterization of the two-mark run. A repeated
configuration has an arithmetic witness no larger than t+3, where
t is the later occurrence. The second alternative is an obstruction
to identifying recurrence with failure of Goldbach.
-/
set_option autoImplicit false
set_option maxHeartbeats 3900000
namespace TM17.Overlap
variable {a b n t : ℕ}

def Bad (n : ℕ) : Prop := 4≤n ∧ 2∣n ∧ ¬Has n

def TwinsOnly (n : ℕ) : Prop :=
  6≤n ∧ n%6=4 ∧ Has n ∧ ∀ a b : ℕ, a.Prime → b.Prime → a+b=n →
    11≤a ∧ 11≤b ∧ (a+2).Prime ∧ (b+2).Prime

theorem notSmall (bad : ready n=false) (pa : a.Prime) (ha : 5≤a)
    (aa : (a+2).Prime) (bb : (b+2).Prime) (hb : 5≤b) (eq : a+b=n) : 11≤a := by
  have g := startTwin pa ha aa
  have odd := (Nat.prime_def_lt'.mp pa).2 2 (by decide) (by omega)
  have ne : a≠5 := by
    intro h
    have v := safeReady (n:=n) ⟨b+2,3,by omega,by decide,bb,by decide,by omega,.inl rfl⟩
    rw [bad] at v
    contradiction
  omega

theorem separate : Fails n ↔ Bad n ∨ TwinsOnly n := by
  constructor
  · rintro ⟨hn,he,fail⟩
    by_cases h : Has n
    · obtain ⟨res,g⟩ := exceptional hn he (by simp [fail]) h
      right
      refine ⟨hn,res,h,?_⟩
      intro a b pa pb eq
      obtain ⟨ha,hb,aa,bb⟩ := g a b pa pb eq
      exact ⟨notSmall fail pa ha aa bb hb eq,notSmall fail pb hb bb aa ha (by omega),aa,bb⟩
    exact .inl ⟨by omega,he,h⟩
  rintro (⟨h,e,no⟩|⟨h,res,_,all⟩)
  · have ne : n≠4 := by
      intro g
      exact no ⟨2,2,by decide,by decide,by omega⟩
    have hn : 6≤n := by omega
    refine ⟨hn,e,?_⟩
    by_contra! g
    obtain ⟨a,b,_,_,pa,pb,eq,_⟩ := (selector hn e).mp (by simpa using g)
    exact no ⟨a,b,pa,pb,eq⟩
  · have e : 2∣n := by omega
    refine ⟨h,e,?_⟩
    by_contra! g
    obtain ⟨a,b,_,_,pa,pb,eq,guard⟩ := (selector h e).mp (by simpa using g)
    obtain ⟨_,hi,aa,_⟩ := all a b pa pb eq
    rcases guard with x|x
    · omega
    exact x aa

theorem recurrence : (∃ t, RepeatAt t) ↔ ∃ n, Bad n ∨ TwinsOnly n := by
  rw [cycleIff]
  exact exists_congr fun _ => separate

theorem timedRepeat (h : RepeatAt t) : ∃ n, (Bad n ∨ TwinsOnly n) ∧ n≤t+3 := by
  obtain ⟨n,g,le⟩ := timedFail h
  exact ⟨n,separate.mp g,le⟩

theorem firstCircuit (h : ∃ t, RepeatAt t) :
    ∃ n u, (Bad n ∨ TwinsOnly n) ∧
      (∀ m, m<n → ¬(Bad m ∨ TwinsOnly m)) ∧
      0<period n ∧
      ∀ j, run board (view seed) (u+j*period n)=some (view (anchor n [] [])) := by
  obtain ⟨m,fail⟩ := cycleIff.mp h
  obtain ⟨n,first,_⟩ := least fail
  obtain ⟨u,_,g⟩ := atFirst first
  exact ⟨n,u,separate.mp first.1,fun _ lt bad => first.2 _ lt (separate.mpr bad),positive n,g⟩

theorem noRepeatGoldbach (free : ¬∃ t, RepeatAt t) (n : ℕ) (hn : 4≤n) (he : 2∣n) :
    Has n := by
  by_contra bad
  exact free (recurrence.mpr ⟨n,.inl ⟨hn,he,bad⟩⟩)

theorem criterion :
    (¬∃ t, RepeatAt t) ↔
    (∀ n, 4≤n → 2∣n → Has n) ∧ (∀ n, ¬TwinsOnly n) := by
  constructor
  · intro free
    exact ⟨noRepeatGoldbach free,fun n h => free (recurrence.mpr ⟨n,.inr h⟩)⟩
  rintro ⟨all,avoid⟩ loop
  obtain ⟨n,bad|twins⟩ := recurrence.mp loop
  · exact bad.2.2 (all n bad.1 bad.2.1)
  exact avoid n twins

end TM17.Overlap
#print axioms TM17.Overlap.separate
#print axioms TM17.Overlap.recurrence
#print axioms TM17.Overlap.timedRepeat
#print axioms TM17.Overlap.firstCircuit
#print axioms TM17.Overlap.noRepeatGoldbach
#print axioms TM17.Overlap.criterion
