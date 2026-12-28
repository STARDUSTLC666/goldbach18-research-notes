import BridgeBoot
/-! A blank route through the exact (3,3) success representation. The
subsequent 50-move rule explains why the branch does not test (5,3). -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16384
namespace TM17.Bridge

def odd : Slots :=
  .reverse (some (true,true,0)) (some (true,true,0)) (some (true,false,3)) none

theorem arrive : run (table odd) (blank 15) 45 =
    some (view (accepted 3 3 [] [false,false])) := by
  have g : Go (table odd) 45 (padded 15 1 12) (accepted 3 3 [] [false,false]) := by
    unfold Go;decide +kernel
  rw [←start 15 1 12]
  exact iterate_sound g

theorem firstReset : run (table odd) (blank 15) 55 =
    some (view (shortened 3 3 [] [])) := by
  rw [show 55=45+10 by decide,run_add,arrive,Option.bind_some]
  exact iterate_sound (ten odd 3 (by decide : 2≤3) [] [])

def edge (l : Bits) : Tape 17 := R 3 l [false,true,false,false,false,true,true]
def rear (l : Bits) := zero 4 (one 2 l)

theorem composite : run (table odd) (blank 15) 104 =
    some (view (gate 6 1 [] (zero 3 [true,true]))) := by
  rw [show 104=55+49 by decide,run_add,firstReset,Option.bind_some]
  have g : Go (table odd) 49 (shortened 3 3 [] []) (gate 6 1 [] (zero 3 [true,true])) := by
    unfold Go;decide +kernel
  exact iterate_sound g

def safe (z : Tape 17) : Bool :=
  !(decide (z.s=1) && z.here && z.right[5]?.getD false)

def clear : ℕ → Tape 17 → Bool
  | 0, _ => true
  | n+1, z => safe z && ((finiteStep (table odd) z).map (clear n)).getD false

def verified : ℕ → Tape 17 → Option (Tape 17)
  | 0,x => some x
  | n+1,x => if safe x then (finiteStep (table odd) x).bind (verified n) else none

theorem clean {a b : Tape 17} {k : ℕ} (g : verified k a=some b) :
    Go (table odd) k a b ∧ clear k a=true := by
  induction k generalizing a with
  | zero => exact ⟨g,rfl⟩
  | succ k ih =>
    rw [verified] at g
    split at g
    · rename_i valid
      obtain ⟨z,step,rest⟩ := Option.bind_eq_some_iff.mp g
      have h : Go (table odd) 1 a z := step
      obtain ⟨u,v⟩ := ih rest
      exact ⟨(h.plus u).time (by omega),by rw [clear,valid,step];exact v⟩
    contradiction

theorem concat {a b c : Tape 17} {k j : ℕ} (g : verified k a=some b)
    (h : verified j b=some c) : verified (k+j) a=some c := by
  induction k generalizing a with
  | zero => obtain rfl := Option.some.inj g; rw [Nat.zero_add]; exact h
  | succ k ih =>
    rw [verified] at g
    split at g
    · rename_i valid
      obtain ⟨z,step,rest⟩ := Option.bind_eq_some_iff.mp g
      rw [Nat.succ_add,verified,ite_eq_left valid,step,Option.bind_some]
      exact ih rest
    contradiction

theorem path (l : Bits) : verified 50 (edge l)=some (edge (rear l)) := by
  have h0 : verified 5 ⟨3,l,false,[true,false,false,false,true,true]⟩ = some ⟨2,true::false::false::true::true::l,true,[true]⟩ := rfl
  have h1 : verified 5 ⟨2,true::false::false::true::true::l,true,[true]⟩ = some ⟨2,true::false::false::false::true::true::false::false::true::true::l,false,[]⟩ := rfl
  have h2 : verified 5 ⟨2,true::false::false::false::true::true::false::false::true::true::l,false,[]⟩ = some ⟨4,true::false::false::true::true::l,true,[true,false,false,true,true]⟩ := rfl
  have h3 : verified 5 ⟨4,true::false::false::true::true::l,true,[true,false,false,true,true]⟩ = some ⟨10,false::false::false::true::false::false::true::true::l,false,[true,true]⟩ := rfl
  have h4 : verified 5 ⟨10,false::false::false::true::false::false::true::true::l,false,[true,true]⟩ = some ⟨4,false::true::false::false::false::false::true::false::false::true::true::l,true,[true]⟩ := rfl
  have h5 : verified 5 ⟨4,false::true::false::false::false::false::true::false::false::true::true::l,true,[true]⟩ = some ⟨4,false::true::false::false::true::true::l,false,[true,false,false,false,true,true]⟩ := rfl
  have h6 : verified 5 ⟨4,false::true::false::false::true::true::l,false,[true,false,false,false,true,true]⟩ = some ⟨7,false::true::true::l,false,[false,true,false,true,false,false,false,true,true]⟩ := rfl
  have h7 : verified 5 ⟨7,false::true::true::l,false,[false,true,false,true,false,false,false,true,true]⟩ = some ⟨5,false::true::true::false::true::true::l,false,[true,false,false,false,true,true]⟩ := rfl
  have h8 : verified 5 ⟨5,false::true::true::false::true::true::l,false,[true,false,false,false,true,true]⟩ = some ⟨8,true::l,true,[true,true,false,false,false,true,false,false,false,true,true]⟩ := rfl
  have h9 : verified 5 ⟨8,true::l,true,[true,true,false,false,false,true,false,false,false,true,true]⟩ = some ⟨3,false::false::false::false::true::true::l,false,[true,false,false,false,true,true]⟩ := rfl
  exact (concat (concat (concat (concat (concat (concat (concat (concat (concat h0 h1) h2) h3) h4) h5) h6) h7) h8) h9)

theorem cycle (l : Bits) : Go (table odd) 50 (edge l) (edge (rear l)) := (clean (path l)).1

def tail : ℕ → Bits
  | 0 => zero 6 [true]
  | n+1 => rear (tail n)

theorem ray (n : ℕ) : run (table odd) (blank 15) (104+50*n)=some (view (edge (tail n))) := by
  induction n with
  | zero => exact composite
  | succ n ih =>
    rw [show 104+50*(n+1)=104+50*n+50 by omega,run_add,ih,Option.bind_some]
    exact iterate_sound (cycle _)

theorem alive (t : ℕ) : ∃ c, run (table odd) (blank 15) t=some c := by
  have g := ray t
  rw [show 104+50*t=t+(104+49*t) by omega,run_add] at g
  obtain ⟨c,hc,_⟩ := Option.bind_eq_some_iff.mp g
  exact ⟨c,hc⟩

theorem avoids {a : Tape 17} {n i : ℕ} (h : clear n a=true) (lt : i<n)
    (l r : Bits) :
    run (table odd) (view a) i≠some (view (pair 5 3 l r)) := by
  induction n generalizing i a with
  | zero => omega
  | succ n ih =>
    rw [clear,Bool.and_eq_true] at h
    cases i with
    | zero =>
      intro eq
      have eq' : view a=view (pair 5 3 l r) := Option.some.inj eq
      have state : a.s=1 := congrArg Prod.fst eq'
      have head : a.here=true := congrArg (fun c : Config 17 => c.2 0) eq'
      have six : a.right[5]?.getD false=true := congrArg (fun c : Config 17 => c.2 6) eq'
      have ok := h.1
      simp [safe,state,head,six] at ok
    | succ i =>
      obtain ⟨_,t⟩ := h
      cases e : finiteStep (table odd) a with
      | none => rw [e] at t;contradiction
      | some z =>
        rw [e] at t
        have oneMove : Go (table odd) 1 a z := e
        rw [show i+1=1+i by omega,run_add,iterate_sound oneMove,Option.bind_some]
        exact ih t (by omega)

theorem avoidPair (t : ℕ) (l r : Bits) :
    run (table odd) (blank 15) t≠some (view (pair 5 3 l r)) := by
  by_cases early : t<104
  · have h : clear 104 (padded 15 1 12)=true := by decide +kernel
    rw [←start 15 1 12]
    exact avoids h early l r
  have h : clear 50 (edge (tail ((t-104)/50)))=true := (clean (path _)).2
  rw [show t=104+50*((t-104)/50)+(t-104)%50 by omega,run_add,ray,Option.bind_some]
  exact avoids h (by omega) l r

end TM17.Bridge
#print axioms TM17.Bridge.arrive
#print axioms TM17.Bridge.firstReset
#print axioms TM17.Bridge.composite
#print axioms TM17.Bridge.ray
#print axioms TM17.Bridge.alive
#print axioms TM17.Bridge.avoidPair
