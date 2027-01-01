import EJSafe
/-! The rewind submachine has a simple collision rule. A leading one
travels to the next one, stops on a pair, and joins B on a longer run. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace TM103.Stack
open ZeroStart TM102.EJ TM102.EJ.S

def atO (l : Bits) : Option ℕ := if front l then none else some 0

theorem checkO (l r : Bits) : Result (view (Lpos O l r)) (atO l) := by
  unfold Lpos atO
  cases front l
  · exact ⟨_,rfl,by rw [stepView];rfl⟩
  · exact Or.inl (pull (right1 (show prog O true=some (true,true,B) from rfl) _ _)
      (anyB _ _))

theorem oneQ (l r : Bits) :
    Result (view ⟨Q,l,true::r⟩) (delay 1 (atO l)) :=
  via 1 rfl (checkO l (false::r))

theorem endP (l r : Bits) :
    Result (view ⟨P,true::l,false::r⟩) (delay 2 (atO l)) :=
  via 2 rfl (checkO l (false::true::r))

def readP (l r : Bits) : Option ℕ :=
  if front r then none else delay 3 (atO l)

theorem oneP (l r : Bits) :
    Result (view ⟨P,l,true::r⟩) (readP l r) := by
  unfold readP
  cases r with
  | nil =>
    have h := (SameBits.zeros 1).symm
    rw [rightEq P (SameBits.refl l) (h.cons true)]
    exact via 3 rfl (checkO l [false,true])
  | cons b r =>
    cases b
    · exact via 3 rfl (checkO l (false::true::r))
    · change Live (view ⟨P,l,true::true::r⟩)
      obtain ⟨k,m,u,_,_⟩ := uncons r
      rw [rightEq P (SameBits.refl _) ((u.cons _).cons _)]
      apply earlier (across (show prog P true=some (true,true,P) from rfl) (k+2) l (false::m))
      rw [pad_s,pad_s]
      exact endP (true::pad true k l) m

def bead : Bits → Option ℕ
  | [] => none
  | false::r => delay 1 (bead r)
  | [true] => none
  | true::false::r => delay 5 (bead (true::r))
  | true::true::r => if front r then none else some 4
termination_by r => r.length

theorem checkBead (l r : Bits) :
    Result (view ⟨E,false::l,r⟩) (bead r) := by
  induction h : r.length using Nat.strongRecOn generalizing l r with
  | ind n ih =>
    cases r with
    | nil => rw [bead];exact atTail (.scan E _ (by simp))
    | cons b r =>
      cases b
      · rw [bead]
        exact via 1 rfl (ih r.length (by simp at h;omega) (false::l) r rfl)
      cases r with
      | nil => rw [bead];exact atTail (.bead l)
      | cons b r =>
        cases b
        · rw [bead]
          exact via 5 rfl (ih (true::r).length (by simp at h ⊢;omega) (false::l) (true::r) rfl)
        · rw [bead]
          have p := oneP (false::false::l) r
          unfold readP at p
          cases f : front r <;> rw [f] at p
          · exact via 1 (z:=some 3) rfl p
          · exact via 1 (z:=none) rfl p

def leftRun : Bits → ℕ
  | [] => 0
  | false::_ => 0
  | true::l => leftRun l + 1

def rewind (l r : Bits) :=
  delay (3*leftRun l+3) (bead (pad true (leftRun l) r))

theorem delayAdd (u v : ℕ) (z : Option ℕ) :
    delay (u+v) z=delay u (delay v z) := by
  cases z with
  | none => rfl
  | some t => simp [delay,Nat.add_assoc]

theorem zeroQ (l r : Bits) :
    Result (view ⟨Q,l,false::r⟩) (rewind l r) := by
  induction l generalizing r with
  | nil =>
    rw [rightEq Q (show SameBits [] [false] from (SameBits.zeros 1).symm) (SameBits.refl _)]
    exact via 3 rfl (checkBead [false] r)
  | cons b l ih =>
    cases b
    · exact via 3 rfl (checkBead (false::l) r)
    · unfold rewind
      rw [leftRun,show 3*(leftRun l+1)+3=3+(3*leftRun l+3) by omega,
        ←pad_append,delayAdd]
      exact via 3 rfl (ih (true::r))

end TM103.Stack
#print axioms TM103.Stack.zeroQ
