import BeaconZero
import BeaconTwo
/-! An arbitrary computable mixture of the two Beacon17 reset lengths.
The header is fixed at row 6. Each block contains either 11 or 0011.
A hardware guard forbids 11 when n+1 is prime. The second condition can
ask an auxiliary predicate (evaluated on n+4) to skip row n+2.
This generalizes BeaconInfinite's locality argument for one nonperiodic input.
-/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace TM17.Beacon.Plan
variable (f : ℕ → Bool) {i j k t m : ℕ}

def wide (n : ℕ) : Bool :=
  decide (n+1).Prime || (decide (n+3).Prime && f (n+4))

theorem wideIff (n : ℕ) :
    wide f n = true ↔ (n+1).Prime ∨ (n+3).Prime ∧ f (n+4) = true := by
  simp [wide]

def line : ℕ → ℕ
  | 0 => 6
  | k+1 => let n := line k; if wide f n then n+4 else n+2

theorem stepLine (k : ℕ) : line f (k+1) =
    if wide f (line f k) then line f k+4 else line f k+2 := rfl

theorem linear (k : ℕ) : 6+2*k ≤ line f k ∧ line f k ≤ 6+4*k ∧ 2∣line f k := by
  induction k with
  | zero => exact ⟨le_rfl,le_rfl,show 2∣6 by decide⟩
  | succ k ih => rw [stepLine]; split <;> omega

theorem growth (k : ℕ) : line f k+2 ≤ line f (k+1) ∧ line f (k+1) ≤ line f k+4 := by
  rw [stepLine]
  split <;> omega

def block (i : ℕ) (r : Bits) : Bits :=
  if wide f (line f i) then more r else short r

def prefixAt (i : ℕ) : ℕ → Bits → Bits
  | 0, r => r
  | k+1, r => block f i (prefixAt (i+1) k r)

theorem prefixAdd (i k d : ℕ) (r : Bits) :
    prefixAt f i (k+d) r = prefixAt f i k (prefixAt f (i+k) d r) := by
  induction k generalizing i with
  | zero => rw [Nat.zero_add,Nat.add_zero]; rfl
  | succ k ih =>
    rw [Nat.succ_add,prefixAt,prefixAt,ih,show i+1+k=i+(k+1) by omega]

theorem prefixBits {a b : ℕ} (ha : j<2*a) (hb : j<2*b) (i : ℕ) (r s : Bits) :
    (prefixAt f i a r)[j]? = (prefixAt f i b s)[j]? := by
  induction a generalizing b i j with
  | zero => omega
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      rw [prefixAt,prefixAt,block,block]
      split
      · rcases j with _|_|_|_|j
        all_goals first | rfl | exact ih (j:=j) (b:=b) (by omega) (by omega) (i+1)
      · rcases j with _|_|j
        all_goals first | rfl | exact ih (j:=j) (b:=b) (by omega) (by omega) (i+1)

def input : Config 17 := (1,fun z =>
  (view (entry 6 (prefixAt f 0 z.toNat []))).2 z)

theorem agree (k : ℕ) (z : ℤ) (hz : z≤6+2*(k:ℤ)) :
    (input f).2 z=(view (entry 6 (prefixAt f 0 k []))).2 z := by
  cases z with
  | negSucc j => rfl
  | ofNat j =>
    change (j:ℤ)≤_ at hz
    by_cases small : j≤6
    · have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
      rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    obtain ⟨d,rfl⟩ : ∃ d,j=d+7 := ⟨j-7,by omega⟩
    exact congrArg (fun z : Option Bool => z.getD false)
      (prefixBits f (a:=d+7) (b:=k) (j:=d) (by omega) (by omega) 0 [] [])

theorem localHalt (h : t≤6+2*k) :
    run machine (input f) t=none ↔ run machine (view (entry 6 (prefixAt f 0 k []))) t=none :=
  locality rfl (fun z hz => agree f k z (by omega))

theorem oneRow (ok : Has (line f i)) :
    ∃ t, 4+2*i≤t ∧ ∀ r, Go machine t (entry (line f i) (block f i r))
      (entry (line f (i+1)) r) := by
  obtain ⟨lo,_,he⟩ := linear f i
  have hn : 6≤line f i := by omega
  rw [stepLine]
  unfold block
  by_cases h : wide f (line f i)=true
  · simp only [h,ite_true]
    obtain ⟨t,pos,g⟩ := row hn he ok
    have := entryDelay hn pos (g [])
    exact ⟨t,by omega,g⟩
  simp only [ite_eq_right h]
  obtain ⟨t,pos,g⟩ := rowTwo hn he (fun hp => h ((wideIff f _).mpr (.inl hp))) ok
  have := entryDelay hn pos (g [])
  exact ⟨t,by omega,g⟩

theorem path (yes : ∀ j, i≤j → j<i+k → Has (line f j)) :
    ∃ t, k*(2*i+k+3)≤t ∧ ∀ r, Go machine t (entry (line f i) (prefixAt f i k r))
      (entry (line f (i+k)) r) := by
  induction k generalizing i with
  | zero => exact ⟨0,by simp,fun r => Go.refl _ _⟩
  | succ k ih =>
    obtain ⟨u,hu,first⟩ := oneRow f (yes i le_rfl (by omega))
    obtain ⟨v,hv,last⟩ := ih (i:=i+1) (fun j a b => yes j (by omega) (by omega))
    rw [show i+(k+1)=i+1+k by omega]
    refine ⟨u+v,?_,fun r => (first _).plus (last r)⟩
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul] at hv ⊢
    omega

def start : Config 17 := (0,(input f).2)

theorem startIff (t : ℕ) : HaltAt0 (start f) t ↔ HaltAt (input f) t := haltAt0Iff (input f) t

theorem firstStop (bad : ¬Has (line f k)) (past : ∀ j<k, Has (line f j)) :
    ∃ t, HaltAt0 (start f) t := by
  obtain ⟨lo,_,he⟩ := linear f k
  obtain ⟨u,_,g⟩ := path f (k:=k) (i:=0) (fun j _ h => past j (by omega))
  rw [Nat.zero_add] at g
  obtain ⟨v,stop⟩ := failure (by omega) he bad
  let t := u+v
  have h := haltIff.mp (liftHalt (g (prefixAt f k t [])) (stop _))
  change run machine (view (entry 6 (prefixAt f 0 k (prefixAt f k t [])))) t≠none ∧
      run machine (view (entry 6 (prefixAt f 0 k (prefixAt f k t [])))) (t+1)=none at h
  rw [show prefixAt f 0 k (prefixAt f k t []) = prefixAt f 0 (k+t) [] by
    rw [prefixAdd f 0 k t,Nat.zero_add]] at h
  exact ⟨t,(startIff f t).mpr (haltIff.mpr
    ⟨fun e => h.1 ((localHalt f (k:=k+t) (by omega)).mp e),
      (localHalt f (k:=k+t) (by omega)).mpr h.2⟩)⟩

theorem lower (hit : HaltAt0 (start f) t) (past : ∀ j<k, Has (line f j)) :
    k*(k+3)+line f k ≤ t := by
  obtain ⟨lo,_,_⟩ := linear f k
  obtain ⟨u,hu,g⟩ := path f (k:=k) (i:=0) (fun j _ h => past j (by omega))
  simp only [Nat.mul_zero,Nat.zero_add] at hu g
  have dead := (localHalt f (k:=k+t) (by omega : t+1≤6+2*(k+t))).mp
    (haltIff.mp ((startIff f t).mp hit)).2
  rw [prefixAdd,Nat.zero_add] at dead
  have alive := afterSuccess (iterate_sound (g (prefixAt f k t [])))
    (entrySurvives (by omega : 6≤line f k) _)
  by_contra! early
  exact earlier alive (by omega : t+1≤u+line f k) dead

theorem searchIff :
    (∃ t, HaltAt0 (start f) t) ↔ ∃ j, ¬Has (line f j) := by
  classical
  constructor
  · rintro ⟨t,hit⟩
    by_contra! good
    have a := lower f (k:=t) hit (fun j _ => good j)
    have b := linear f t
    omega
  intro h
  exact firstStop f (Nat.find_spec h)
    (fun j e => by_contra (fun no => Nat.find_min h e no))

theorem timed (hit : HaltAt0 (start f) t) :
    ∃ k, Bad (line f k) ∧ (∀ j<k, Has (line f j)) ∧ k*(k+3)+line f k≤t := by
  classical
  have h := (searchIff f).mp ⟨t,hit⟩
  let k := Nat.find h
  obtain ⟨lo,_,he⟩ := linear f k
  have past (j : ℕ) (lt : j<k) : Has (line f j) := by
    by_contra no
    exact Nat.find_min h lt no
  exact ⟨k,⟨by omega,⟨line f k/2,by omega⟩,
    fun p q hp hq eq => Nat.find_spec h ⟨p,q,hp,hq,eq⟩⟩,past,lower f hit past⟩

end TM17.Beacon.Plan
#print axioms TM17.Beacon.Plan.oneRow
#print axioms TM17.Beacon.Plan.path
#print axioms TM17.Beacon.Plan.searchIff
#print axioms TM17.Beacon.Plan.timed
