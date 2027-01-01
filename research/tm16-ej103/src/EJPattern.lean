import EJLocal
/-! The only unbounded right-hand test reads up to one cell after
the second one. Its exact time is a weighted sum of two gaps. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace TM103.Stack
open ZeroStart TM102.EJ TM102.EJ.S

def twoMarks (x y : ℕ) (tail : Bits) :=
  pad false x (true::pad false y (true::tail))

theorem second (x y : ℕ) (tail : Bits) (stop : front tail=false) :
    bead (twoMarks x y tail)=some (x+5*y+4) := by
  unfold twoMarks
  induction x with
  | zero =>
    rw [show ∀ l : Bits, pad false 0 l=l from fun _ => rfl]
    induction y with
    | zero =>
      rw [show pad false 0 (true::tail)=true::tail from rfl,bead,stop]
      rfl
    | succ y ih =>
      rw [pad_s,bead,ih]
      change some (5+(0+5*y+4))=some (0+5*(y+1)+4)
      congr 1
      omega
  | succ x ih =>
    rw [pad_s,bead,ih]
    change some (1+(x+5*y+4))=some (x+1+5*y+4)
    congr 1
    omega

theorem secondIff (r : Bits) (t : ℕ) :
    bead r=some t ↔ ∃ x y tail, r=twoMarks x y tail ∧
      front tail=false ∧ t=x+5*y+4 := by
  constructor
  · intro e
    induction h : r.length using Nat.strongRecOn generalizing r t with
    | ind n ih =>
      cases r with
      | nil => rw [bead] at e;contradiction
      | cons b r =>
        cases b
        · rw [bead] at e
          obtain ⟨k,w,eq⟩ := delayed e
          obtain ⟨x,y,m,a,b,d⟩ := ih _ (by simp at h;exact (show r.length<n by omega)) r k w rfl
          exact ⟨x+1,y,m,by unfold twoMarks at *;rw [pad_s,a],b,by omega⟩
        cases r with
        | nil => rw [bead] at e;contradiction
        | cons b r =>
          cases b
          · rw [bead] at e
            obtain ⟨k,w,eq⟩ := delayed e
            obtain ⟨x,y,m,a,b,d⟩ := ih (true::r).length (by simp at h ⊢;omega) (true::r) k w rfl
            unfold twoMarks at a
            cases x with
            | succ x =>
              rw [pad_s] at a
              simp at a
            | zero =>
              have val : r=pad false y (true::m) := (List.cons.inj a).2
              refine ⟨0,y+1,m,?_,b,by omega⟩
              unfold twoMarks
              rw [pad_s false y,val];rfl
          · rw [bead] at e
            cases g : front r <;> rw [g] at e
            · exact ⟨0,0,r,rfl,g,(Option.some.inj e).symm⟩
            · contradiction
  · rintro ⟨x,y,m,rfl,ok,rfl⟩
    exact second x y m ok

theorem rewindIff (l r : Bits) (t : ℕ) :
    rewind l r=some t ↔ ∃ x y tail,
      pad true (leftRun l) r=twoMarks x y tail ∧ front tail=false ∧
      t=3*leftRun l+3+(x+5*y+4) := by
  constructor
  · intro e
    obtain ⟨k,h,u⟩ := delayed e
    obtain ⟨x,y,m,a,b,d⟩ := (secondIff _ _).mp h
    exact ⟨x,y,m,a,b,by omega⟩
  · rintro ⟨x,y,m,a,b,d⟩
    unfold rewind
    rw [a,second _ _ _ b,d]
    rfl

/-- Truncation on the right can hide an arbitrarily late halt. -/
theorem noRightCut (k : ℕ) : ∃ l r : Bits,
    Stops step (view ⟨Q,l,r⟩) (5*(k+2)) ∧ ∀ t, ¬Stops step (view ⟨Q,l,r.take k⟩) t := by
  let r := false::pad false k [true]
  refine ⟨[true],r,?_,?_⟩
  · rw [halting]
    change delay 6 (bead (true::pad false k [true]))=some (5*(k+2))
    rw [spaced]
    change some (6+(5*k+4))=some (5*(k+2))
    congr 1
    omega
  have u : r.take k = List.replicate k false := by
    change (pad false (k+1) [true]).take k=_
    unfold pad
    rw [List.take_append_of_le_length (by simp),List.take_replicate,min_eq_left (by omega)]
  rw [u]
  intro t e
  rw [halting] at e
  have emptyHead : front (List.replicate k false)=false := by cases k <;> rfl
  rw [predict,readQ,emptyHead] at e
  change delay 6 (bead (true::(List.replicate k false).tail))=some t at e
  obtain ⟨j,v,_⟩ := delayed e
  have empty (n : ℕ) : bead (true::List.replicate n false)=none := by
    induction n with
    | zero => rw [List.replicate_zero,bead]
    | succ n ih => rw [List.replicate_succ,bead,ih];rfl
  rw [List.tail_replicate,empty] at v
  contradiction

end TM103.Stack
#print axioms TM103.Stack.rewindIff
#print axioms TM103.Stack.noRightCut
