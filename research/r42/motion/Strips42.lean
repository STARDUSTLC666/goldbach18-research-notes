import Flood42
/-! On separated stretches the raw spin test returns early every time.
Combining ordinary left-to-right and right-to-left applications forces
large solid rectangles of entries and of exclusions. -/
set_option autoImplicit false
set_option maxHeartbeats 3700000
namespace New18.Room.Flow42
open Rotor34
variable {I : Fence} {J : Label} {t m n k u v : ℕ}

/-- A consecutive band of lengths on which a positive-radius return
prevents the free exit. The indexing is uniform between the two arms. -/
def Silent (t n : ℕ) := ∀ j<n, ¬Free (2*(t+j)+3)

/-- A finite, elementary construction of a common stride. -/
theorem common_stride (n b : ℕ) : ∃ t>b, ∀ j<n, ∃ a>0, t=(2*j+3)*a := by
  induction n with
  | zero => exact ⟨b+1,by omega,by intro j a;omega⟩
  | succ n ih =>
    obtain ⟨u,v,w⟩ := ih
    refine ⟨(2*n+3)*u,lt_of_lt_of_le v (Nat.le_mul_of_pos_left _ (by omega)),?_⟩
    intro j a
    rcases lt_or_eq_of_le (show j≤n by omega) with l|rfl
    · obtain ⟨d,f,e⟩ := w j l
      exact ⟨(2*n+3)*d,by positivity,by rw [e];ring⟩
    exact ⟨u,by omega,rfl⟩

theorem silent_band (n b : ℕ) : ∃ t>b, Silent t n := by
  obtain ⟨t,h,c⟩ := common_stride n b
  refine ⟨t,h,?_⟩
  intro j l
  obtain ⟨a,v,e⟩ := c j l
  rw [e,show 2*((2*j+3)*a+j)+3=2*j+3+(2*j+3)*(2*a) by ring]
  exact break_stride _ _ (by omega) (by omega)

lemma advance (h : Stable I) (g : Between I J) (w : J (u+1) v)
    (b : ¬(Free (2*u+3) ∧ Free (2*v+3))) : J u (v+1) := by
  by_contra z
  have c : ![u+1,v+1]∈cut J :=
    ⟨show 1≤u+1 by omega,show 1≤v+1 by omega,w,z⟩
  have e := cut_free h g c
  change Free (2*(u+1)+1) ∧ Free (2*(v+1)+1) at e
  apply b; rwa [show 2*(u+1)+1=2*u+3 by omega,show 2*(v+1)+1=2*v+3 by omega] at e

lemma move_left (h : Stable I) (g : Between I J) (e : Silent t n) (z : m≤n)
    (s : J (t+m) v) : J t (v+m) := by
  induction m generalizing v with
  | zero => exact s
  | succ m ih =>
    have c := advance h g s (fun q => e m (by omega) q.1)
    rw [show v+(m+1)=v+1+m by omega]
    exact ih (by omega) c

lemma move_right (h : Stable I) (g : Between I J) (e : Silent t n) (z : m≤n)
    (s : J (u+m) t) : J u (t+m) := by
  induction m generalizing u with
  | zero => exact s
  | succ m ih =>
    rw [show u+(m+1)=u+1+m by omega] at s
    exact advance h g (ih (by omega) s) (fun q => e m (by omega) q.2)

def Safe (I : Fence) := ∀ r, ¬edge I r
def Start (I : Fence) := I 0 fullBlank

theorem allow_band (h : Stable I) (g : Between I J) (s : Start I) (f : Safe I)
    (e : Silent t n) (a : 0<t) (b : v≤n) : J t v := by
  have w := all_past h (h.home s) (by decide) (by decide) (by decide)
    (fun r _ => f r) (t+v) (by omega)
  have u := move_left h g e b (g.start w (by omega))
  rwa [zero_add] at u

theorem reject_band (h : Stable I) (g : Between I J) (f : Safe I)
    (e : Silent t n) (a : 0<t) (b : u≤n) : ¬J u t := by
  intro y
  rw [←Nat.zero_add u] at y
  exact f (t+u) (g.stop (move_right h g e b y) (by omega))

theorem rectangle (h : Stable I) (g : Between I J) (s : Start I) (f : Safe I)
    (b w : ℕ) :
    ∃ t>b, (∀ i≤w, ∀ j≤b, J (t+i) j) ∧ (∀ i≤b, ∀ j≤w, ¬J i (t+j)) := by
  obtain ⟨t,a,e⟩ := silent_band (w+b) b
  have u (i : ℕ) (l : i≤w) : Silent (t+i) b := by
    intro j r
    rw [Nat.add_assoc]
    exact e (i+j) (by omega)
  exact ⟨t,a,fun i l _ v => allow_band h g s f (u i l) (by omega) v,
    fun _ v j l => reject_band h g f (u j l) (by omega) v⟩

end New18.Room.Flow42
#print axioms New18.Room.Flow42.silent_band
#print axioms New18.Room.Flow42.allow_band
#print axioms New18.Room.Flow42.reject_band
#print axioms New18.Room.Flow42.rectangle
