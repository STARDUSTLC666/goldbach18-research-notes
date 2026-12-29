import SoloEdit
/-! The fastest one-edit launch does not search the next row. -/
set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 9800000
namespace TM17.Solo.Edit

def wide (x : Tape 17) : Bool :=
  x.s == 12 && x.here && x.left[0]?.getD false && x.left[1]?.getD false &&
    (x.left[2]?.getD false || x.left[3]?.getD false) && !(x.right[0]?.getD false) &&
    x.right[1]?.getD false && x.right[2]?.getD false && x.right[3]?.getD false

def avoids : ℕ → Tape 17 → Bool
  | 0,_ => true
  | n+1,x => !wide x && match finiteStep fast x with
    | none => false
    | some y => avoids n y

def stage (l : Bits) : Tape 17 :=
  ⟨3, true::true::true::false::true::true::l, false,
    [true,true,false,true,true,true,true,false]⟩
def extra (l : Bits) := false::true::true::l

theorem thirtyTwo : run fast (blank 16) 32=some (row 6) := by
  rw [←view_vacant]
  exact iterate_sound (show Go fast 32 (vacant 16) (base 6 [] []) from rfl)

theorem before : avoids 354 (vacant 16) = true := by decide +kernel
theorem first : Go fast 354 (vacant 16) (stage [false,false]) := by rfl
theorem block (l : Bits) : Go fast 265 (stage l) (stage (extra l)) := by rfl
theorem during (l : Bits) : avoids 265 (stage l) = true := by rfl


def sample (x : Config 17) : Bool :=
  x.1 == 12 && x.2 0 && x.2 (-1) && x.2 (-2) && (x.2 (-3) || x.2 (-4)) &&
    !(x.2 1) && x.2 2 && x.2 3 && x.2 4

theorem wideRow (n : ℕ) (hn : 8≤n) : sample (row n)=true := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+8 := ⟨n-8,by omega⟩
  rfl

theorem excludes {b t n : ℕ} (hn : 8≤n) (ht : t<b) {x : Tape 17}
    (h : avoids b x=true) : run fast (view x) t≠some (row n) := by
  induction b generalizing x t with
  | zero => omega
  | succ b ih =>
    rw [avoids,Bool.and_eq_true] at h
    obtain ⟨f,g⟩ := h
    cases t with
    | zero =>
      intro eq
      have r : (!sample (view x))=true := f
      rw [Option.some.inj eq,wideRow _ hn] at r
      contradiction
    | succ t =>
      cases e : finiteStep fast x with
      | none => rw [e] at g;contradiction
      | some y =>
        rw [e] at g
        have a : run fast (view x) 1=some (view y) := iterate_sound
          (show iterate fast x 1=some y from e)
        rw [Nat.add_comm t 1,run_add,a,Option.bind_some]
        exact ih (by omega) g

def tapeTail : ℕ → Bits
  | 0 => [false,false]
  | k+1 => extra (tapeTail k)

theorem atBlock (k : ℕ) :
    run fast (blank 16) (354+265*k) = some (view (stage (tapeTail k))) := by
  induction k with
  | zero => rw [←view_vacant];exact iterate_sound first
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,run_add,ih,Option.bind_some]
    exact iterate_sound (block _)

theorem neverWide (n t : ℕ) (hn : 8≤n) : run fast (blank 16) t≠some (row n) := by
  by_cases lt : t<354
  · rw [←view_vacant]
    exact excludes hn lt before
  let k := (t-354)/265
  let j := (t-354)%265
  have eq : t=354+265*k+j := by unfold k j;omega
  rw [eq,run_add,atBlock,Option.bind_some]
  exact excludes hn (by unfold j;omega : j<265) (during _)

theorem ends (k : ℕ) :
    (view (stage (tapeTail k))).2 (.negSucc (3*k+5))=true ∧
    (view (stage (tapeTail k))).2 7=true := by
  refine ⟨?_,rfl⟩
  change (stage (tapeTail k)).left[3*k+5]?.getD false=true
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ]
    exact ih

theorem nonrepeating : Function.Injective (run fast (blank 16)) := by
  have h0 : Repeat.inside (blank (16:Fin 17)) 0 0 := by intro i h;contradiction
  have no {i j : ℕ} (lt : i<j) (e : run fast (blank 16) i=run fast (blank 16) j) : False := by
    obtain ⟨l,r⟩ := ends j
    have v := Repeat.speed h0 lt e (atBlock j) l r
    omega
  intro i j e
  rcases lt_trichotomy i j with lt|eq|gt
  · exact (no lt e).elim
  · exact eq
  exact (no gt e.symm).elim

end TM17.Solo.Edit
#print axioms TM17.Solo.Edit.thirtyTwo
#print axioms TM17.Solo.Edit.atBlock
#print axioms TM17.Solo.Edit.neverWide
#print axioms TM17.Solo.Edit.nonrepeating
