import VerifyGoldbach
/-! EXTERNAL certificate generator. pick performs bounded Goldbach search
in Lean, outside the Turing machine. The input depends on this search.
It is an explicit witness to the existential tape criterion. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace TM17.Verify
variable {k n t : ℕ}

def pick (n : ℕ) : ℕ → ℕ
  | 0 => 2
  | r+1 => if Nat.Prime (r+1) ∧ Nat.Prime (n-(r+1)) then r+1 else pick n r

theorem pickBounds (n r : ℕ) :
    (pick n r).Prime ∧ (pick n r=2 ∨ pick n r≤r) := by
  induction r with
  | zero => exact ⟨Nat.prime_two,Or.inl rfl⟩
  | succ r ih =>
    rw [pick]
    split
    · next h => exact ⟨h.1,Or.inr le_rfl⟩
    exact ⟨ih.1,ih.2.imp_right (fun h => by omega)⟩

theorem pickSuccess (n r p : ℕ) (lo : p≤r) (h : p.Prime) (q : (n-p).Prime) :
    (n-pick n r).Prime := by
  induction r with
  | zero => have := h.two_le;omega
  | succ r ih =>
    rw [pick]
    split
    · next c => exact c.2
    next c =>
      by_cases e : p=r+1
      · subst p;exact False.elim (c ⟨h,q⟩)
      exact ih (by omega)

def firstPart (k : ℕ) := pick (target k) (target k-2)
def secondPart (k : ℕ) := target k-firstPart k
def canonical (i : ℕ) := if i%2=0 then firstPart (i/2) else secondPart (i/2)

theorem evenAt (k : ℕ) : canonical (2*k)=firstPart k := by
  unfold canonical
  rw [ite_eq_left (by omega),show 2*k/2=k by omega]

theorem oddAt (k : ℕ) : canonical (2*k+1)=secondPart k := by
  unfold canonical
  rw [ite_eq_right (by omega),show (2*k+1)/2=k by omega]

theorem firstPrime (k : ℕ) : (firstPart k).Prime := (pickBounds _ _).1

theorem firstLe (k : ℕ) : firstPart k+2≤target k := by
  have h := (pickBounds (target k) (target k-2)).2
  have b := lower k
  unfold firstPart
  omega

theorem secondIff (k : ℕ) : (secondPart k).Prime ↔ Has (target k) := by
  constructor
  · intro h
    have lo := firstLe k
    exact ⟨_,_,firstPrime k,h,by unfold secondPart;omega⟩
  rintro ⟨p,q,hp,hq,e⟩
  have lo := hq.two_le
  exact pickSuccess (target k) (target k-2) p (by omega) hp (by rw [←e,Nat.add_sub_cancel_left];exact hq)

theorem admissible : Admissible canonical := by
  constructor
  · intro i
    have lo := firstLe (i/2)
    unfold canonical
    split
    · exact (firstPrime _).two_le
    unfold secondPart
    omega
  intro i
  have lo := firstLe i
  rw [evenAt,oddAt,secondPart]
  omega

theorem canonicalAccept : ¬Stops canonical ↔ Strong := by
  refine ⟨certificate admissible,?_⟩
  intro g
  apply (allPrime admissible.1).mpr
  intro i
  unfold canonical
  split
  · exact firstPrime _
  exact (secondIff _).mpr (g _ (lower _) ⟨i/2+2,by unfold target;omega⟩)

theorem existsCertificate :
    Strong ↔ ∃ f, Admissible f ∧ ¬Stops f :=
  ⟨fun h => ⟨canonical,admissible,canonicalAccept.mpr h⟩,
    fun ⟨_,v,b⟩ => certificate v b⟩

theorem firstBad (h : First canonical k) :
    ∃ j, k=2*j+1 ∧ Bad (target j) ∧ ∀ n, Bad n → target j≤n := by
  let j := k/2
  have odd : k=2*j+1 := by
    by_contra ne
    apply h.2
    have eq : k=2*j := by unfold j at *;omega
    rw [eq,evenAt]
    exact firstPrime _
  have no : ¬Has (target j) := by
    intro yes
    apply h.2
    rw [odd,oddAt]
    exact (secondIff _).mpr yes
  refine ⟨j,odd,isBad no,?_⟩
  intro n b
  obtain ⟨i,rfl⟩ := enumerate b.1 b.2.1
  by_contra! lt
  have lo : 2*i+1<k := by unfold target at lt;omega
  have q := h.1 _ lo
  rw [oddAt] at q
  obtain ⟨p,q,a,c,e⟩ := (secondIff i).mp q
  exact b.2.2 p q a c e

theorem canonicalTimed (dead : run table (stream canonical) t=none) :
    ∃ j, Bad (target j) ∧ (∀ n, Bad n → target j≤n) ∧
      j*j+13*j+12≤t ∧ target j≤2*t+4 ∧
      ∀ u, run table (stream canonical) u=none ↔ elapsed canonical (2*j+1)<u := by
  obtain ⟨k,h,_,bound⟩ := timed admissible.1 dead
  obtain ⟨j,rfl,b,minimal⟩ := firstBad h
  rw [baseStep,width admissible] at bound
  have s := admissible.2 j
  unfold target at s
  exact ⟨j,b,minimal,by omega,by unfold target;omega,
    (outputAt (admissible.1 _) h).2.2.2.2.2⟩

theorem canonicalHalt : Stops canonical ↔ ∃ n, Bad n := by
  constructor
  · rintro ⟨_,dead⟩
    obtain ⟨j,b,_⟩ := canonicalTimed dead
    exact ⟨_,b⟩
  rintro ⟨n,b⟩
  obtain ⟨j,rfl⟩ := enumerate b.1 b.2.1
  obtain ⟨t,_,dead⟩ := counterForces admissible b
  exact ⟨t,dead⟩

end TM17.Verify
#print axioms TM17.Verify.canonicalAccept
#print axioms TM17.Verify.existsCertificate
#print axioms TM17.Verify.canonicalTimed
#print axioms TM17.Verify.canonicalHalt
