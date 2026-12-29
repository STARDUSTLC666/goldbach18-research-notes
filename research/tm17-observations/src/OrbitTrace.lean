import OrbitEdge
import OrbitWord
/-! Extract the six finite recordings from a single run. -/
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 12000
namespace TM17.Next.Orbit
open Touch History
def probe (i : ℕ) : ℤ :=
  let a := (0xe0c0a080604080604040406080406080a0c0e1012141618171513110f0d0b0907050907053436043634050507090b0d0f11131517191a1816181a19040406080a0c0b0004060414041405070507090806040404060804040507050c050706000405040507050405040604060406050a0506040500060407090704040508040605040508050400040404040507050405040504090505040404040d04060405050509040504050507050406040d0f0d040604050705050704060407090a05060406040f110f04040607050b090709070514051400040604060809070405080a0806040507080604050406040604060404060806040405040604060705050406040c05050604050406040604050404040604050405050a0c0a08050405040405090704040404040404050505040504040404040507050406050a0506040b050b0404040405080508 >>> (8*i)) % 256
  if a%2=1 then -((a/2 : ℕ) : ℤ) else (a/2 : ℕ)
def whereAt (i : ℕ) : Fin 3 × ℕ :=
  if i≤115 then (0,i-0+0) else
  if i≤192 then (1,i-116+0) else
  if i≤210 then (1,i-193+182) else
  if i≤231 then (1,i-211+260) else
  if i≤259 then (1,i-232+353) else
  if i≤327 then (2,i-260+0) else
  (0,0)
def inspectTape (i : ℕ) (x y : Tape 17) : Bool :=
  let w := whereAt i
  witnessAt x (probe i) && decide (
    whereAt (i+1)=(w.1,w.2+1) ∧
    x.here=input (chart i) ∧
    out (key (view x))=(write (chart i),dir (chart i)) ∧
    ¬flag (view x) ∧ ¬flag (view y))

def check (i : ℕ) : Bool :=
  let w := whereAt i
  match iterate machine (root w.1) w.2 with
  | none => false
  | some x =>
    match finiteStep machine x with
    | none => false
    | some y => inspectTape i x y

def scan : ℕ → ℕ → Tape 17 → Bool
  | 0,_,_ => true
  | n+1,i,x =>
    match finiteStep machine x with
    | none => false
    | some y => inspectTape i x y && scan n (i+1) y

def fromAt (i n : ℕ) : Bool :=
  let w := whereAt i
  match iterate machine (root w.1) w.2 with
  | none => false
  | some x => scan n i x

theorem segment {i n : ℕ} (h : fromAt i n=true) (j : ℕ) (h₁ : i ≤ j) (h₂ : j<i+n) :
    check j=true := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    unfold fromAt at h
    dsimp only at h
    cases e : iterate machine (root (whereAt i).1) (whereAt i).2 with
    | none => rw [e] at h; contradiction
    | some x =>
      rw [e] at h
      change scan (n+1) i x=true at h
      rw [scan] at h
      cases d : finiteStep machine x with
      | none => rw [d] at h; contradiction
      | some y =>
        rw [d] at h
        obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
        by_cases eq : j=i
        · subst j
          unfold check
          dsimp only
          rw [e]
          dsimp only
          rw [d]
          exact a
        apply ih (i:=i+1) _ (by omega) (by omega)
        have w : whereAt (i+1)=((whereAt i).1,(whereAt i).2+1) :=
          (of_decide_eq_true (Bool.and_eq_true_iff.mp a).2).1
        unfold fromAt
        dsimp only
        rw [w]
        dsimp only
        have t : iterate machine (root (whereAt i).1) ((whereAt i).2+1)=some y := by
          change (iterate machine _ _).bind (finiteStep machine)=_
          rw [e]
          exact d
        rw [t]
        exact b

theorem verified : ∀ i : Fin length, chart i.val<8 → check i.val=true := by
  have checks : fromAt 0 115 ∧ fromAt 116 76 ∧ fromAt 193 17 ∧ fromAt 211 20 ∧
      fromAt 232 27 ∧ fromAt 260 67 := by decide +kernel
  obtain ⟨a,b,c,d,e,f⟩ := checks
  have splitAt : ∀ i : Fin length, chart i.val<8 →
      i.val<115 ∨ (116≤i.val ∧ i.val<192) ∨ (193≤i.val ∧ i.val<210) ∨
      (211≤i.val ∧ i.val<231) ∨ (232≤i.val ∧ i.val<259) ∨ (260≤i.val ∧ i.val<327) := by
    decide +kernel
  intro i h
  rcases splitAt i h with z|⟨l,r⟩|⟨l,r⟩|⟨l,r⟩|⟨l,r⟩|⟨l,r⟩
  · exact segment a _ (by omega) z
  · exact segment b _ l r
  · exact segment c _ l r
  · exact segment d _ l r
  · exact segment e _ l r
  exact segment f _ l r

theorem examples {i : ℕ} (hi : chart i<8) :
    ∃ x y, run machine (view (root (whereAt i).1)) (whereAt i).2=some x ∧
      step machine x=some y ∧ Uneven x.2 ∧
      whereAt (i+1)=((whereAt i).1,(whereAt i).2+1) ∧
      x.2 0=input (chart i) ∧ out (key x)=(write (chart i),dir (chart i)) ∧
      ¬flag x ∧ ¬flag y := by
  have le : i<length := by unfold length chart at *;split at hi <;> omega
  have g : check i=true := verified ⟨i,le⟩ hi
  unfold check at g
  dsimp only at g
  cases e : iterate machine (root (whereAt i).1) (whereAt i).2 with
  | none => rw [e] at g; contradiction
  | some x =>
    rw [e] at g
    dsimp only at g
    cases d : finiteStep machine x with
    | none => rw [d] at g; contradiction
    | some y =>
      rw [d] at g
      obtain ⟨f,v⟩ := Bool.and_eq_true_iff.mp g
      refine ⟨view x,view y,iterate_sound e,iterate_sound (show Go machine 1 x y from d),
        ⟨probe i,of_decide_eq_true f⟩,?_⟩
      exact of_decide_eq_true v

variable {k : ℕ} {M : Machine k} {a : Config k} {offset : ℕ}

/-- The hidden state may depend arbitrarily on time and preceding computation. -/
def Tracks (M : Machine k) (a : Config k) (offset : ℕ) : Prop :=
  ∀ t x, run machine initial t=some x → ¬flag x → 0<t →
    ∃ s, run M a (offset+t)=some (s,x.2)

theorem observations (h : Tracks M a offset) : ∃ q, Atlas M q chart := by
  choose t ht using visible
  let u := fun i => t (whereAt i).1 + (whereAt i).2
  let q := fun i => ((run M a (offset + u i)).getD a).1
  refine ⟨q,⟨?_⟩⟩
  intro i hi
  obtain ⟨x,y,r,e,asym,link,read,outEq,nx,ny⟩ := examples hi
  have hx : run machine initial (u i)=some x := by
    unfold u
    rw [run_add,ht]
    exact r
  have hy : run machine initial (u i+1)=some y := by rw [run_add,hx];exact e
  have pos (i : Fin 3) : 0<t i := by
    by_contra! bad
    have a := ht i
    rw [show t i=0 by omega] at a
    have e := congrArg Prod.fst (Option.some.inj (show some initial=some (view (root i)) from a))
    exact (show ∀ j, initial.1≠(view (root j)).1 by decide +kernel) i e
  have positive : 0<u i := Nat.add_pos_left (pos _) _
  obtain ⟨v,hv⟩ := h _ _ hx nx positive
  obtain ⟨w,hw⟩ := h _ _ hy ny (by omega)
  have inc : u (i+1)=u i+1 := by unfold u;rw [link];exact (Nat.add_assoc ..).symm
  have qi : q i=v := by unfold q;rw [hv];rfl
  have qj : q (i+1)=w := by unfold q;rw [inc,hw];rfl
  rw [←Nat.add_assoc,run_add,hv,Option.bind_some] at hw
  change (act M v (x.2 0)).map (paint x.2)=some (w,y.2) at hw
  obtain ⟨m,hm,hedge⟩ := Option.map_eq_some_iff.mp hw
  rw [qi,qj,←read,hm]
  apply congrArg some
  apply uniqueMove _ asym
  rw [hedge]
  have e' := shape e
  change paint x.2 ((out (key x)).1,(out (key x)).2,(op (key x)).2.2)=y at e'
  rw [outEq] at e'
  rw [←e']
  rfl
end TM17.Next.Orbit
#print axioms TM17.Next.Orbit.verified
#print axioms TM17.Next.Orbit.observations
