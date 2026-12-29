import SoloSpec
/-! One permanent edit, with arbitrary starting label, on a blank tape. -/
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 6000000
namespace TM17.Solo.Edit

abbrev State := Fin 17
abbrev Key := State × Bool
abbrev Action := Option (Move 17)
def code (x : Tape 17) : Key := (x.s,x.here)

def edit (k : Key) (v : Action) : Machine 17 := fun s =>
  if s=k.1 then if k.2 then ((table s).1,v) else (v,(table s).2) else table s

def keyH : Key := (7,false)
def jump : Action := some (true,false,16)
def fast := edit keyH jump
def ok (x : Tape 17) : Bool :=
  x.s != 12 || !(x.here && !(x.right[0]?.getD false) && x.left[0]?.getD false && x.left[2]?.getD false &&
                  x.right[1]?.getD false && x.right[2]?.getD false && x.right[3]?.getD false)

def push : Action := some (true,true,0)
def second := edit keyH push

def shortStarts (s : State) (r : ℕ) :=
  (s=16 ∧ r=36) ∨ (s=14 ∧ r=35) ∨ (s=9 ∧ r=34) ∨
  (s=3 ∧ r=33) ∨ (s=15 ∧ r=32)
instance (s : State) (r : ℕ) : Decidable (shortStarts s r) := by
  unfold shortStarts
  infer_instance

def allowed (s : State) (k : Key) (v : Action) (r : ℕ) :=
  k=keyH ∧ ((v=jump ∧ shortStarts s r) ∨ (v=push ∧ s=16 ∧ r=0))
instance (s : State) (k : Key) (v : Action) (r : ℕ) : Decidable (allowed s k v r) := by
  unfold allowed
  infer_instance

def path (m : Machine 17) (allow : ℕ → Bool) : ℕ → Tape 17 → Bool
  | 0,x => ok x || allow 0
  | n+1,x => (ok x || allow (n+1)) && match finiteStep m x with
    | none => true
    | some y => path m allow n y

def fresh (s : State) (n : ℕ) (x : Tape 17) (v : Action) :=
  path (edit (code x) v) (fun i => decide (allowed s (code x) v i)) n x

def scan (s : State) : ℕ → Tape 17 → List Key → Bool
  | 0,x,_ => ok x
  | n+1,x,l => ok x && (decide (code x ∈ l) ||
      decide (∀ w d : Bool, ∀ a : State, fresh s (n+1) x (some (w,d,a))=true)) &&
    match finiteStep table x with
    | none => true
    | some y => scan s n y (code x::l)

def check (s : State) := scan s 68 (vacant s) []

end TM17.Solo.Edit
