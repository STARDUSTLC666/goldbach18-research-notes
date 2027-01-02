import MapTrack
import MapEqual
/-! Sharpness on an initially blank tape. A single missing slot at N0
permits 185 steps. Four total variants agree up to 191 steps, two to 192. -/
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 22000000
namespace QuickMap
open ZeroStart QuickStream

def sample (b d : Bool) (i : ℕ) :=
  let a := if i<186 then ink i else decide (i<189 ∨ i=190)
  let q := phase i
  let z := if i<186 then rd i else decide (i=188 ∨ i≥190)
  a ^^ pick false b d (16+2*q.val+z.toNat)

def field (w : ℕ → Bool) : ℕ → Int → Bool
  | 0,_ => false
  | i+1,x => if x=location i then w i else field w i x

def checks (p : Rules Q16) (w : ℕ → Bool) (k : ℕ) :=
  ∀ i : Fin k, p (phase i.val) (field w i.val (location i.val)) =
    some (w i.val,right i.val,phase (i.val+1))

instance (p : Rules Q16) (w : ℕ → Bool) (k : ℕ) : Decidable (checks p w k) := by
  unfold checks
  infer_instance

def build (p : Rules Q16) (w : ℕ → Bool) (k : ℕ) (ok : checks p w k) : Track p id k :=
  ⟨field w,w,fun i hi => ok ⟨i,hi⟩,fun _ _ _ => rfl⟩

def missing : Rules Q16 :=
  fun q b => if q=13 ∧ b=false then none else source q b

theorem ok185 : checks missing (sample false false) 185 := by decide +kernel
theorem ok191 : ∀ b d, checks (machine b d) (sample b d) 191 := by decide +kernel
theorem ok192 : ∀ b, checks (machine b false) (sample b false) 192 := by decide +kernel
theorem sameTable : ∀ q z, machine false false q z=source q z := by decide +kernel

theorem unique : ∀ b d x y, machine b d 6 false=machine x y 6 false →
    machine b d 13 false=machine x y 13 false → b=x ∧ d=y := by decide +kernel

def realize (k : ℕ) (p : Rules Q16) := ∃ a : Track p id k, ∀ x, a.tape 0 x=false

theorem all191 (p : Rules Q16) : realize 191 p ↔ ∃ b d, p=machine b d := by
  constructor
  · rintro ⟨a,v⟩
    obtain ⟨b,d,e⟩ := four a (by decide) v
    exact ⟨b,d,funext fun q => funext fun z => e q z⟩
  · rintro ⟨b,d,rfl⟩
    exact ⟨build _ _ _ (ok191 b d),fun _ => rfl⟩

theorem all192 (p : Rules Q16) : realize 192 p ↔ ∃ b, p=machine b false := by
  constructor
  · rintro ⟨a,v⟩
    obtain ⟨b,e⟩ := two a (by decide) v
    exact ⟨b,funext fun q => funext fun z => e q z⟩
  · rintro ⟨b,rfl⟩
    exact ⟨build _ _ _ (ok192 b),fun _ => rfl⟩

theorem sharp : IsGreatest {k : ℕ | ∃ (p : Rules Q16) (f : Q16 → Q16),
    Nonempty (Track p f k) ∧ ∃ q z, p q z=none} 185 := by
  refine ⟨⟨missing,id,⟨build _ _ _ ok185⟩,13,false,rfl⟩,?_⟩
  rintro k ⟨p,f,⟨a⟩,m⟩
  by_contra! h
  have v := (bound a (by omega)).2 m
  simp at v

end QuickMap
#print axioms QuickMap.all191
#print axioms QuickMap.all192
#print axioms QuickMap.sharp
