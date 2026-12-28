import RelayReset
/-! A single 17-state machine with Q1 undefined. Its supplied data
can ask either polarity for a single n, or prescribe a finite search
over n, n+2, ..., n+2k. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace TM17.Relay

def machine := table none

def HaltAt (x : Config 17) (t : ℕ) : Prop := ∃ y, run machine x t=some y ∧ step machine y=none
def Halts (x : Config 17) := ∃ t, HaltAt x t
def Live (x : Config 17) := ∀ t, run machine x t ≠ none

variable {x y : Tape 17} {t n k : ℕ}

theorem haltAfter (h : Go machine t x y) (stop : step machine (view y)=none) :
    HaltAt (view x) t := ⟨view y,iterate_sound h,stop⟩

theorem haltDead {c : Config 17} (h : HaltAt c t) : run machine c (t+1)=none := by
  obtain ⟨z,g,dead⟩ := h
  change (run machine c t).bind _=none
  rw [g,Option.bind_some,dead]

theorem deadHalts {c : Config 17} (h : run machine c t=none) : Halts c := by
  induction t with
  | zero => contradiction
  | succ t ih =>
    change (run machine c t).bind _=none at h
    cases eq : run machine c t with
    | none => exact ih eq
    | some y =>
      rw [eq,Option.bind_some] at h
      exact ⟨t,y,eq,h⟩

theorem notHalt {c : Config 17} (h : Live c) : ¬Halts c := by
  rintro ⟨m,g⟩
  exact h _ (haltDead g)

theorem beforeLive (g : Go machine t x y) (h : Live (view y)) : Live (view x) := by
  intro i dead
  have endBad : run machine (view x) (i+t)=none := by rw [run_add,dead];rfl
  rw [Nat.add_comm,run_add,iterate_sound g,Option.bind_some] at endBad
  exact h i endBad

theorem stayRight (p q : ℕ) (l : Bits) : Live (view (accepted p q l [])) := by
  intro i dead
  have u := iterate_sound (rightDrift none p q i l)
  change run machine _ (5+i)=_ at u
  rw [Nat.add_comm,run_add,dead] at u
  contradiction

theorem stayLeft (q : ℕ) (r : Bits) : Live (view (lost q [] r)) := by
  intro i dead
  have u := iterate_sound (leftDrift none q i r)
  change run machine _ i=_ at u
  rw [dead] at u
  contradiction

theorem stopYes (p q : ℕ) (l : Bits) : step machine (view (yes p q l))=none := rfl
theorem stopNo (q : ℕ) (l r : Bits) : step machine (view (no q l r))=none := rfl

theorem positiveIff (hn : 4≤n) : Halts (view (input n [] force)) ↔ Has n := by
  constructor
  · intro dead
    by_contra bad
    obtain ⟨t,_,h⟩ := failure none hn bad []
    exact notHalt (beforeLive (h force) (stayLeft _ _)) dead
  · intro good
    obtain ⟨p,q,_,_,_,_,t,_,h⟩ := success none hn good []
    exact ⟨t+16,haltAfter ((h force).plus (chooseYes none p q _)) (stopYes _ _ _)⟩

/-- Encode k more rows, increasing the sum by two each time. -/
def more : ℕ → ℕ → Bits → Bits
  | _,0,r => r
  | n,k+1,r => load (n+2) (more (n+2) k r)

def block (n k : ℕ) (l r : Bits) := input n (true::l) (more n k r)

theorem safe (hn : 4≤n) (ok : ∀ i≤k, Has (n+2*i)) (l : Bits) :
    Live (view (block n k l [])) := by
  induction k generalizing n l with
  | zero =>
    obtain ⟨p,q,_,_,_,_,t,_,g⟩ :=
      success none hn (show Has n from ok 0 le_rfl) (true::l)
    exact beforeLive (g []) (stayRight p q _)
  | succ k ih =>
    obtain ⟨p,q,_,_,_,_,t,_,g⟩ :=
      success none hn (show Has n from ok 0 (by omega)) (true::l)
    have later : ∀ i≤k, Has (n+2+2*i) := by
      intro i hi
      rw [show n+2+2*i=n+2*(i+1) by omega]
      exact ok _ (by omega)
    have hand := nextRow none (n:=n+2) (by omega) p q (false::true::l) (more (n+2) k [])
    exact beforeLive ((g _).plus hand) (ih (by omega) later _)

/-- A failed row causes a genuine halt after a uniform number of steps
independent of every bit appended beyond the block. -/
theorem unsafeBlock (hn : 4≤n) (bad : ∃ i≤k, ¬Has (n+2*i)) (l : Bits) :
    ∃ t, ∀ r, HaltAt (view (block n k l r)) t := by
  induction k generalizing n l with
  | zero =>
    obtain ⟨i,hi,h⟩ := bad
    obtain rfl : i=0 := by omega
    obtain ⟨t,_,g⟩ := failure none hn h (true::l)
    exact ⟨t+1,fun r => haltAfter ((g r).plus (chooseNo none _ l r)) (stopNo _ _ _)⟩
  | succ k ih =>
    by_cases good : Has n
    · have another : ∃ i≤k, ¬Has (n+2+2*i) := by
        obtain ⟨i,hi,h⟩ := bad
        have pos : 0<i := by
          by_contra! low
          rw [show n+2*i=n by omega] at h
          exact h good
        exact ⟨i-1,by omega,by rw [show n+2+2*(i-1)=n+2*i by omega];exact h⟩
      obtain ⟨p,q,_,_,_,_,t,_,g⟩ := success none hn good (true::l)
      obtain ⟨u,next⟩ := ih (by omega) another (archive p q (false::true::l))
      refine ⟨t+(3*(n+2)+19)+u,?_⟩
      intro r
      obtain ⟨y,path,halt⟩ := next r
      have reset := nextRow none (n:=n+2) (by omega) p q (false::true::l) (more (n+2) k r)
      have bridge : Go machine (t+(3*(n+2)+19)) (block n (k+1) l r)
          (block (n+2) k (archive p q (false::true::l)) r) := (g _).plus reset
      refine ⟨y,?_,halt⟩
      rw [run_add,iterate_sound bridge,Option.bind_some]
      exact path
    · obtain ⟨t,_,g⟩ := failure none hn good (true::l)
      exact ⟨t+1,fun r => haltAfter ((g (more n (k+1) r)).plus (chooseNo none _ l _))
        (stopNo _ _ _)⟩

theorem blockIff (hn : 4≤n) (k : ℕ) (l : Bits) :
    Halts (view (block n k l [])) ↔ ∃ i≤k, ¬Has (n+2*i) := by
  constructor
  · intro dead
    by_contra! good
    exact notHalt (safe hn good l) dead
  · intro bad
    obtain ⟨t,h⟩ := unsafeBlock hn bad l
    exact ⟨t,h []⟩

theorem negativeIff (hn : 4≤n) : Halts (view (input n [true] [])) ↔ ¬Has n := by
  change Halts (view (block n 0 [] [])) ↔ _
  rw [blockIff hn]
  simp

end TM17.Relay
#print axioms TM17.Relay.positiveIff
#print axioms TM17.Relay.negativeIff
#print axioms TM17.Relay.safe
#print axioms TM17.Relay.unsafeBlock
#print axioms TM17.Relay.blockIff
