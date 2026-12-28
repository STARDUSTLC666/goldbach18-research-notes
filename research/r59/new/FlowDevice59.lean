import FlowMarker59
import RawLimit40
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000
namespace New18.Room.Flow59
open Head Rotor34 Flow41 Orbit31 Control Contact36 Flow58
variable {i j k t u a b n m s p q : ℕ} {X Y Z : Conf} {c d e f l h : ℤ}


-- An input stream consists solely of readings of one fixed square.
def stamp (f : ℕ → Bool) (t : ℕ) := decide (5 ≤ t) && !f t &&
  f (t-1) && f (t-2) && f (t-3) && f (t-4) && f (t-5)

def scan (f : ℕ → Bool) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | n+1 =>
    if stamp f (n+1) then (n+1,0)
    else ((scan f n).1, (scan f n).2 + if f n=false ∧ f (n+1)=true then 1 else 0)

def stream (x : ℕ) := fun n => Flow41.square n x
def meter (x : ℕ) := scan (stream x)
def deadline (x : ℕ) := 5*(2*x+15)^5/432
def sample (x : ℕ) := meter x (deadline x)

/-- No future samples are needed to produce an output. -/
theorem online (f g : ℕ → Bool) (a : ∀ i≤n, f i=g i) : scan f n=scan g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : stamp f (n+1)=stamp g (n+1) := by
      unfold stamp
      rw [a _ le_rfl,a _ (Nat.sub_le _ 1),a _ (Nat.sub_le _ 2),
        a _ (Nat.sub_le _ 3),a _ (Nat.sub_le _ 4),a _ (Nat.sub_le _ 5)]
    rw [scan,scan,h,ih (fun _ e => a _ (by omega)),a _ (by omega : n≤n+1),a _ le_rfl]

lemma stamp_iff (x t : ℕ) : stamp (stream x) t=true ↔ Signal x t := by
  simp [stamp,stream,Signal]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨d,y⟩,z⟩,w⟩,b⟩,a⟩,e⟩
    refine ⟨d,y,?_⟩
    intro i l h
    have : i=t-1 ∨ i=t-2 ∨ i=t-3 ∨ i=t-4 ∨ i=t-5 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl <;> assumption
  rintro ⟨d,y,w⟩
  repeat' first | exact d | exact y | apply And.intro | apply w
  all_goals omega

theorem final_stamp {x : ℕ} (g : Good (x+1)) :
    stamp (stream x) (Flow54.start (x+1))=true ∧
    ∀ t, Flow54.start (x+1)<t → stamp (stream x) t=false := by
  refine ⟨(stamp_iff _ _).mpr (marker g),?_⟩
  intro t l
  apply (Bool.not_eq_true _).mp
  rw [stamp_iff]
  have e := no_later (Flow54.beginning g) (by omega) (by decide) l
  rwa [show (↑(x+1:ℕ):ℤ)-1=x by omega] at e

theorem restored {x : ℕ} (g : Good (x+1)) (n : ℕ) :
    meter x (Flow54.start (x+1)+n)=
      (Flow54.start (x+1),Flow58.pulse x (Flow54.start (x+1)) n) := by
  obtain ⟨y,z⟩ := final_stamp g
  unfold meter
  induction n with
  | zero =>
    rw [Nat.add_zero,Flow58.pulse]
    have := (marker g).1
    obtain ⟨t,h⟩ : ∃ t, Flow54.start (x+1)=t+1 := ⟨Flow54.start (x+1)-1,by omega⟩
    rw [h] at y ⊢
    rw [scan,ite_eq_left y]
  | succ n ih =>
    rw [←Nat.add_assoc,scan,ite_eq_right (Bool.not_eq_true _ |>.mpr (z _ (by omega))),ih,
      Flow58.pulse]
    rfl

theorem finish_by {x : ℕ} (g : Good (x+1)) : Flow54.start (x+1+1) ≤ deadline x := by
  have y := Flow40.endpoint g
  rw [show 2*(x+1)+13=2*x+15 by omega] at y
  unfold Flow54.start deadline
  omega

end New18.Room.Flow59
#print axioms New18.Room.Flow59.online
#print axioms New18.Room.Flow59.final_stamp
#print axioms New18.Room.Flow59.restored
#print axioms New18.Room.Flow59.finish_by
