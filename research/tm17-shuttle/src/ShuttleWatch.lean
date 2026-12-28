import SplitJoin
/-!
Modified from skayla2007's submission, developed with OpenAI Codex,
in CGandGameEngineLearner/goldbach-proofs (Apache-2.0), revision
72da4dbca55f66fa6244700cfb5bf848726a9e13. See NOTICE for the earlier
skayla2007 and Google DeepMind Cryptids work. Reworked from SplitBase,
SplitTrial and SplitJoin for a 17-state sparse representation on a blank
zero tape. The right boundary now consists of three ones. E is merged into M,
freeing E to search for the terminal triple. This is a local machine.
-/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace TM17.Shuttle
open Split (sweepCost passCost trialCost hit Marker mark testTime)
def table : Machine 17
  | 0 => (some (false,true,0),some (false,true,10))
  | 1 => (some (false,true,1),some (true,false,12))
  | 2 => (some (true,false,9),some (true,false,15))
  | 3 => (some (false,true,4),some (true,true,14))
  | 4 => (some (false,true,4),some (true,true,3))
  | 5 => (some (false,true,5),some (false,false,12))
  | 6 => (some (false,false,6),some (true,false,7))
  | 7 => (some (false,false,8),some (false,false,7))
  | 8 => (some (false,true,11),some (true,true,0))
  | 9 => (some (false,false,9),some (true,true,14))
  | 10 => (some (true,true,13),some (false,true,3))
  | 11 => (some (true,true,11),some (true,true,5))
  | 12 => (some (true,false,6),some (true,true,1))
  | 13 => (some (false,true,13),some (false,true,1))
  | 14 => (some (false,true,16),some (true,false,16))
  | 15 => (some (false,false,15),some (false,false,2))
  | _ => (some (true,true,1),some (true,false,2))


/-- A test applied to the run by an external observer. The machine
has no halting instruction. Only the state and three nearby bits matter. -/
def readout (c : Config 17) : Option Bool :=
  if c.1=3 then
    if c.2 0 && !c.2 (-1) && c.2 1 then some true else none
  else if c.1=1 then
    if c.2 0 && c.2 (-1) then some false else none
  else none

/-- An external readout of the head and its immediate right neighbour. -/
def adjacent (c : Config 17) : Option Bool :=
  if c.1=14 then
    if c.2 0 && c.2 1 then some true else none
  else if c.1=12 then
    if c.2 0 && c.2 1 then some false else none
  else none

def watchedStep (x : Tape 17) : Option (Tape 17) :=
  if readout (view x) = none ∧ adjacent (view x) = none then finiteStep table x else none

def monitored (x : Tape 17) (n : ℕ) : Option (Tape 17) :=
  Nat.rec (motive := fun _ => Option (Tape 17)) (some x)
    (fun _ prev => prev.bind watchedStep) n

def Track (n : ℕ) (x y : Tape 17) : Prop := monitored x n=some y

section
variable {n m : ℕ} {x y z : Tape 17}

theorem fromGuard (h : watchedStep x=some y) :
    (readout (view x)=none ∧ adjacent (view x)=none) ∧ finiteStep table x=some y := by
  unfold watchedStep at h
  split at h
  · exact ⟨by assumption,h⟩
  · contradiction

theorem Track.plus (a : Track n x y) (b : Track m y z) : Track (n+m) x z := by
  have eq (t : ℕ) : monitored x (n+t)=monitored y t := by
    induction t with
    | zero => exact a
    | succ t ih =>
      change (monitored x (n+t)).bind _=(monitored y t).bind _
      rw [ih]
  unfold Track
  rw [eq]
  exact b

theorem Track.time (a : Track n x y) (e : n=m) : Track m x y := e ▸ a

theorem Track.run (a : Track n x y) : Go table n x y := by
  induction n generalizing y with
  | zero => exact a
  | succ n ih =>
    change (monitored x n).bind watchedStep=some y at a
    obtain ⟨w,h,k⟩ := Option.bind_eq_some_iff.mp a
    change (iterate table x n).bind (finiteStep table)=some y
    exact Option.bind_eq_some_iff.mpr ⟨w,ih h,(fromGuard k).2⟩

theorem Track.earlier (a : Track n x y) (lt : m<n) :
    ∃ w, TM17.run table (view x) m=some (view w) ∧ readout (view w)=none ∧ adjacent (view w)=none := by
  induction n generalizing y with
  | zero => omega
  | succ n ih =>
    change (monitored x n).bind watchedStep=some y at a
    obtain ⟨w,h,k⟩ := Option.bind_eq_some_iff.mp a
    by_cases e : m=n
    · subst m
      exact ⟨w,iterate_sound (Track.run h),(fromGuard k).1⟩
    · exact ih h (by omega)


theorem Track.stepR {s s' : Fin 17} {a b : Bool}
    (h : act table s a=some (b,true,s')) (ok : s≠14 ∧ s≠12 ∧ s≠3 ∧ (s≠1 ∨ a=false)) (l r : Bits) :
    Track 1 (R s l (a :: r)) (R s' (b :: l) r) := by
  have clear : readout (view (R s l (a :: r)))=none ∧
      adjacent (view (R s l (a :: r)))=none := by
    rcases ok with ⟨ho,hm,hs,hb|hb⟩ <;> simp [readout,adjacent,ho,hm,R,view,hs,hb]
  change watchedStep _ = _
  unfold watchedStep
  rw [ite_eq_left clear]
  exact Go.stepR h l r

theorem Track.stepL {s s' : Fin 17} {a b : Bool}
    (h : act table s a=some (b,false,s')) (ok : s≠14 ∧ s≠12 ∧ s≠3 ∧ (s≠1 ∨ a=false)) (l r : Bits) :
    Track 1 (L s (a :: l) r) (L s' l (b :: r)) := by
  have clear : readout (view (L s (a :: l) r))=none ∧
      adjacent (view (L s (a :: l) r))=none := by
    rcases ok with ⟨ho,hm,hs,hb|hb⟩ <;> simp [readout,adjacent,ho,hm,L,view,hs,hb]
  change watchedStep _ = _
  unfold watchedStep
  rw [ite_eq_left clear]
  exact Go.stepL h l r
theorem Track.sweepR {s : Fin 17} {a b : Bool}
    (h : act table s a=some (b,true,s)) (ok : s≠14 ∧ s≠12 ∧ s≠3 ∧ (s≠1 ∨ a=false)) (n : ℕ) (l r : Bits) :
    Track n (R s l (rep a n r)) (R s (rep b n l) r) := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    have st : Track 1 (R s l (rep a (n+1) r)) (R s (b::l) (rep a n r)) :=
      Track.stepR h ok _ _
    have g := st.plus (ih (b::l))
    rw [rep_push, Nat.add_comm 1 n] at g
    exact g

theorem Track.sweepL {s : Fin 17} {a b : Bool}
    (h : act table s a=some (b,false,s)) (ok : s≠14 ∧ s≠12 ∧ s≠3 ∧ (s≠1 ∨ a=false)) (n : ℕ) (l r : Bits) :
    Track n (L s (rep a n l) r) (L s l (rep b n r)) := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    have st : Track 1 (L s (rep a (n+1) l) r) (L s (rep a n l) (b::r)) :=
      Track.stepL h ok _ _
    have g := st.plus (ih (b::r))
    rw [rep_push, Nat.add_comm 1 n] at g
    exact g

end
end TM17.Shuttle
#print axioms TM17.Shuttle.Track.earlier
