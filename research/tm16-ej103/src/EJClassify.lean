import EJBead
/-! Exact halting classifier for all 16 initial states on all finite tapes. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace TM103.Stack
open ZeroStart TM102.EJ TM102.EJ.S

def readQ (l r : Bits) := if front r then delay 1 (atO l) else rewind l r.tail
def fromP (l r : Bits) :=
  if front r then readP l r.tail else delay 1 (readQ l.tail (front l::true::r.tail))
def fromE (l r : Bits) :=
  if front r then delay 1 (fromP (false::l) r.tail) else delay 1 (bead r.tail)
def fromD (l r : Bits) :=
  if front r then delay 1 (fromP l.tail (front l::true::r.tail)) else none
def fromK (l r : Bits) := if front r then delay 1 (fromD (false::l) r.tail) else none
def fromA (l r : Bits) := if front r then none else delay 1 (fromK (false::l) r.tail)
def fromI (l r : Bits) := if front r then none else delay 1 (fromA (false::l) r.tail)

def predict (l r : Bits) : S → Option ℕ
  | A => fromA l r
  | B => none
  | C => none
  | D => fromD l r
  | E => fromE l r
  | F => none
  | G => none
  | H => none
  | I => fromI l r
  | K => fromK l r
  | L => none
  | M => none
  | N => none
  | O => atO r
  | P => fromP l r
  | Q => readQ l r

theorem checkQ (l r : Bits) : Result (view ⟨Q,l,r⟩) (readQ l r) := by
  cases r with
  | nil =>
    rw [rightEq Q (SameBits.refl _) (show SameBits [] [false] from (SameBits.zeros 1).symm)]
    exact zeroQ l []
  | cons b r =>
    cases b
    · exact zeroQ l r
    · exact oneQ l r

theorem checkP (l r : Bits) : Result (view ⟨P,l,r⟩) (fromP l r) := by
  unfold fromP
  cases h : front r
  · exact via 1 (by change (prog P (front r)).map _ = _;rw [h];rfl)
      (checkQ l.tail (front l::true::r.tail))
  · cases r with
    | nil => contradiction
    | cons b r =>
      have e : b=true := h
      subst b
      exact oneP l r

theorem checkE (l r : Bits) : Result (view ⟨E,l,r⟩) (fromE l r) := by
  unfold fromE
  cases h : front r
  · exact via 1 (by change (prog E (front r)).map _ = _;rw [h];rfl)
      (checkBead l r.tail)
  · exact via 1 (by change (prog E (front r)).map _ = _;rw [h];rfl)
      (checkP (false::l) r.tail)

theorem checkD (l r : Bits) : Result (view ⟨D,l,r⟩) (fromD l r) := by
  unfold fromD
  cases h : front r
  · have e : tick prog ⟨D,l,r⟩ = some ⟨B,false::l,r.tail⟩ := by
      change (prog D (front r)).map _ = _;rw [h];rfl
    exact Or.inl (pull (ZeroStart.Path.step e) (anyB _ _))
  · exact via 1 (by change (prog D (front r)).map _ = _;rw [h];rfl)
      (checkP l.tail (front l::true::r.tail))

theorem checkK (l r : Bits) : Result (view ⟨K,l,r⟩) (fromK l r) := by
  unfold fromK
  cases h : front r
  · have e : tick prog ⟨K,l,r⟩ = some ⟨N,false::l,r.tail⟩ := by
      change (prog K (front r)).map _ = _;rw [h];rfl
    exact earlier (ZeroStart.Path.step e) (anyN _ _)
  · exact via 1 (by change (prog K (front r)).map _ = _;rw [h];rfl)
      (checkD (false::l) r.tail)

theorem checkA (l r : Bits) : Result (view ⟨A,l,r⟩) (fromA l r) := by
  unfold fromA
  cases h : front r
  · exact via 1 (by change (prog A (front r)).map _ = _;rw [h];rfl)
      (checkK (false::l) r.tail)
  · cases r with
    | nil => contradiction
    | cons b r =>
      have e : b=true := h
      subst b
      exact oneA _ _

theorem checkI (l r : Bits) : Result (view ⟨I,l,r⟩) (fromI l r) := by
  unfold fromI
  cases h : front r
  · exact via 1 (by change (prog I (front r)).map _ = _;rw [h];rfl)
      (checkA (false::l) r.tail)
  · have e : tick prog ⟨I,l,r⟩ = some ⟨L,false::l,r.tail⟩ := by
      change (prog I (front r)).map _ = _;rw [h];rfl
    exact earlier (ZeroStart.Path.step e) (anyL _ _)

theorem allStates (s : S) (l r : Bits) : Result (view ⟨s,l,r⟩) (predict l r s) := by
  cases s with
  | A => exact checkA l r
  | B => exact Or.inl (anyB l r)
  | C => exact Or.inl (anyC l r)
  | D => exact checkD l r
  | E => exact checkE l r
  | F => exact anyF l r
  | G => exact anyG l r
  | H => exact anyH l r
  | I => exact checkI l r
  | K => exact checkK l r
  | L => exact anyL l r
  | M => exact Or.inl (anyM l r)
  | N => exact anyN l r
  | O =>
    cases r with
    | nil => exact ⟨_,rfl,by rw [stepView];rfl⟩
    | cons b r => exact checkO (b::l) r
  | P => exact checkP l r
  | Q => exact checkQ l r

theorem halting (s : S) (l r : Bits) (t : ℕ) :
    Stops step (view ⟨s,l,r⟩) t ↔ predict l r s=some t := exactResult (allStates s l r) t

theorem foreverIff (s : S) (l r : Bits) :
    (∀ t, ¬ Stops step (view ⟨s,l,r⟩) t) ↔ predict l r s=none := by
  simp only [halting]
  cases predict l r s <;> simp

end TM103.Stack
#print axioms TM103.Stack.allStates
#print axioms TM103.Stack.halting
#print axioms TM103.Stack.foreverIff
