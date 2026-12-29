import CascadeDrift
import Mathlib.Data.Nat.Find
/-! An exact criterion for following consecutive rows without
falling into the right-composite drift. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 8000
namespace TM17.Cascade

def pick : ℕ → ℕ
  | 0 => 0
  | n+1 => if (n+1).Prime then n+1 else pick n

def input (n : ℕ) (l r : Bits) : Tape 17 := pair (n-3) 3 l r
def attempt (n : ℕ) (l r : Bits) : Tape 17 :=
  pair (pick (n-3)) (n-pick (n-3)) l r

abbrev Good (n : ℕ) : Prop := (n-pick (n-3)).Prime

theorem maximal {p : ℕ} (hp : 3≤p) :
    3≤pick p ∧ pick p≤p ∧ (pick p).Prime ∧
    ∀ d, pick p<d → d≤p → ¬d.Prime := by
  match p with
  | 0 => omega
  | k+1 =>
    rw [pick]
    split
    · exact ⟨hp,le_rfl,by assumption,by intros;omega⟩
    · rename_i bad
      have ne : k+1≠3 := fun h => bad (h.symm ▸ (by decide : Nat.Prime 3))
      obtain ⟨a,b,c,d⟩ := maximal (by omega : 3≤k)
      refine ⟨a,by omega,c,?_⟩
      intro i gt le
      by_cases e : i=k+1
      · rw [e];exact bad
      exact d i gt (by omega)
termination_by p

theorem descend {p : ℕ} (hp : 3≤p) (q : ℕ) (l r : Bits) :
    Run board (pair p q l r) (pair (pick p) (p+q-pick p) l r) := by
  match p with
  | 0 => omega
  | k+1 =>
    rw [pick]
    split
    · rw [show k+1+q-(k+1)=q by omega]
      exact Run.refl _
    · rename_i bad
      have ne : k+1≠3 := fun h => bad (h.symm ▸ (by decide : Nat.Prime 3))
      have st := leftComposite hp bad q l r
      have en := descend (by omega : 3≤k) (q+1) l r
      rw [show k+(q+1)=k+1+q by omega] at en
      exact (Run.ofGo st).trans en
termination_by p

variable {n k : ℕ}

theorem arrives (hn : 6≤n) (l r : Bits) :
    Run board (input n l r) (attempt n l r) := by
  have h := descend (by omega : 3≤n-3) 3 l r
  rw [show n-3+3=n by omega] at h
  exact h

theorem leastRight (hn : 6≤n) (good : Good n) :
    let p := pick (n-3)
    p.Prime ∧ (n-p).Prime ∧ 3≤n-p ∧
      ∀ a b, a+b=n → 3≤b → a.Prime → n-p≤b := by
  obtain ⟨_,b,c,d⟩ := maximal (by omega : 3≤n-3)
  refine ⟨c,good,by omega,?_⟩
  intro a b sum ge prime
  by_contra! bad
  exact d a (by omega) (by omega) prime

theorem stepRow (hn : 6≤n) (he : 2 ∣ n) (good : Good n) (l r : Bits) :
    Run1 board (input n l (false::false::r)) (input (n+2) l r) := by
  obtain ⟨hp,hq,ge,_⟩ := leastRight hn good
  have b := (maximal (by omega : 3≤n-3)).2.1
  have e : pick (n-3)+(n-pick (n-3))=n := by omega
  have g := success hp hq ge (by rw [e];exact he) l r
  rw [e,show n-1=n+2-3 by omega] at g
  exact (arrives hn l (false::false::r)).trans_run1 g

theorem failRow (hn : 6≤n) (bad : ¬Good n) (l : Bits) :
    Escapes (input n l []) := by
  obtain ⟨_,b,c,_⟩ := maximal (by omega : 3≤n-3)
  obtain ⟨t,g⟩ := arrives hn l []
  exact (rightEscape c (by omega : 3≤n-pick (n-3)) bad l).before g

/-- One fixed initial word covers k transitions, with arbitrary exterior
strings behind it. No row lengths are preloaded in the right suffix. -/
theorem block (hn : 6≤n) (he : 2 ∣ n) (ok : ∀ i, i<k → Good (n+2*i)) (l r : Bits) :
    ∃ t, k≤t ∧ Go board t (input n l (zero (2*k) r)) (input (n+2*k) l r) := by
  induction k generalizing r with
  | zero => exact ⟨0,le_rfl,rfl⟩
  | succ k ih =>
    obtain ⟨t,b,g⟩ := ih (fun i lt => ok i (by omega)) (false::false::r)
    obtain ⟨j,h,e⟩ := stepRow (by omega : 6≤n+2*k) (by omega) (ok k (by omega)) l r
    have eq : zero (2*k) (false::false::r)=zero (2*(k+1)) r := by
      change rep false (2*k) (rep false 2 r)=_
      rw [rep_add,show 2*k+2=2*(k+1) by omega]
    rw [eq] at g
    rw [show n+2*(k+1)=n+2*k+2 by omega]
    exact ⟨t+j,by omega,g.plus e⟩

theorem pad (n k : ℕ) (l : Bits) :
    view (input n l (zero k []))=view (input n l []) := by
  refine Prod.ext rfl ?_
  funext i
  cases i with
  | negSucc j => rfl
  | ofNat j =>
    cases j with
    | zero => rfl
    | succ j =>
      change (zero 4 (one 2 (zero k [])))[j]?.getD false =
        (zero 4 (one 2 []))[j]?.getD false
      apply Bool.eq_iff_iff.mpr
      simp [zero,one,read_rep]

theorem rows (hn : 6≤n) (he : 2 ∣ n) (ok : ∀ i, i<k → Good (n+2*i)) (l : Bits) :
    ∃ t, k≤t ∧ run board (view (input n l [])) t=some (view (input (n+2*k) l [])) := by
  obtain ⟨t,b,g⟩ := block hn he ok l []
  have h := iterate_sound g
  rw [pad] at h
  exact ⟨t,b,h⟩

theorem stopsProgress (hn : 6≤n) (he : 2 ∣ n) (ok : ∀ i, i<k → Good (n+2*i))
    (bad : ¬Good (n+2*k)) (l : Bits) :
    Drift (view (input n l [])) := by
  obtain ⟨t,_,g⟩ := rows hn he ok l
  obtain ⟨j,s,z,h,a⟩ := escapeDrift (failRow (by omega) bad l)
  refine ⟨t+j,s,z,h,fun i => ?_⟩
  rw [Nat.add_assoc,run_add,g,Option.bind_some]
  exact a i

theorem driftIff (hn : 6≤n) (he : 2 ∣ n) (l : Bits) :
    Drift (view (input n l [])) ↔ ∃ i, ¬Good (n+2*i) := by
  constructor
  · rintro ⟨j,s,z,_,forever⟩
    by_contra! all
    obtain ⟨t,b,g⟩ := rows (k:=j) hn he (fun i _ => all i) l
    have f := forever (t-j)
    rw [show j+(t-j)=t by omega,g] at f
    have bit : true=false := congrArg (fun x : Config 17 => x.2 0) (Option.some.inj f)
    contradiction
  · intro bad
    let k := Nat.find bad
    have notOk : ¬Good (n+2*k) := Nat.find_spec bad
    have ok : ∀ i, i<k → Good (n+2*i) := by
      intro i lt
      by_contra x
      exact Nat.find_min bad lt x
    exact stopsProgress hn he ok notOk l

end TM17.Cascade
#print axioms TM17.Cascade.leastRight
#print axioms TM17.Cascade.stepRow
#print axioms TM17.Cascade.block
#print axioms TM17.Cascade.rows
#print axioms TM17.Cascade.driftIff
