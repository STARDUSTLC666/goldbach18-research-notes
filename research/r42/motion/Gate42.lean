import Path42
import RawWheel40
/-! An abstract choice of observation between consecutive O configurations.
The same obstruction applies to either the tape full of ones in P, or
the O pair to which it leads. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace New18.Room.Flow42
open Rotor34
abbrev Grid := Fin 2 → ℕ
abbrev Label := ℕ → ℕ → Prop

def before (I : Fence) (u v : ℕ) := block I (u+v) (2*u+2) (2*v+2)
def atP (I : Fence) (u v : ℕ) := strip I (u+v) (2*u+2) (2*v+2)
def atO (I : Fence) (u v : ℕ) := block I (u+v) (2*u+1) (2*v+3)

structure Between (I : Fence) (J : Label) : Prop where
  left : ∀ u v, 0<u+v → before I u v → J u v
  right : ∀ u v, 0<u+v → J u v → atO I u v

def grid (J : Label) := {x : Grid | J (x 0) (x 1)}
def cut (J : Label) := {x : Grid |
  1≤x 0 ∧ 1≤x 1 ∧ J (x 0) (x 1-1) ∧ ¬J (x 0-1) (x 1)}
variable {I : Fence} {J : Label} {x : Grid}

lemma Stable.inP (h : Stable I) : Between I (atP I) := by
  constructor
  · intro u v a s
    apply h.fill s (by omega) (by omega)
    intro f
    by_cases w : u=0
    · exact even_blocked v (by omega) f.2
    exact even_blocked u (by omega) f.1
  intro u v _ s
  have b := h.returned s (by omega)
  rw [show 2*u+2-1=2*u+1 by omega] at b
  exact b

lemma Stable.inO (h : Stable I) : Between I (atO I) :=
  ⟨fun u v a s => h.inP.right u v a (h.inP.left u v a s),fun _ _ _ s => s⟩

lemma Stable.inEven (h : Stable I) : Between I (before I) :=
  ⟨fun _ _ _ s => s, h.inO.left⟩

theorem cut_free (h : Stable I) (g : Between I J) (c : x∈cut J) :
    Free (2*x 0+1) ∧ Free (2*x 1+1) := by
  obtain ⟨a,b,y,z⟩ := c
  have v := g.right _ _ (by omega) y
  rw [atO,show 2*(x 1-1)+3=2*x 1+1 by omega] at v
  by_contra w
  have b' := h.lower v (by omega) (by omega) w
  apply z
  apply g.left _ _ (by omega)
  rw [before,show x 0-1+x 1=x 0+(x 1-1) by omega,
    show 2*(x 0-1)+2=2*x 0+1-1 by omega]
  exact b'

/-- A witnessed zero rotation at positive radius forces the exit to be nonzero,
even if an earlier trial ended the sweep. -/
lemma interrupt (i j r : ℕ) (a : 0<r) (e : rotate (i+j) 0 r=0) :
    Rotor34.exit i (r+1+j)≠0 := by
  induction j generalizing i with
  | zero =>
    rw [Nat.add_zero] at e
    rw [Nat.add_zero,Rotor34.exit,ite_eq_left e]
    omega
  | succ j ih =>
    rw [←Nat.add_assoc,Rotor34.exit]
    split
    · omega
    exact ih (i+1) (by rwa [show i+1+j=i+(j+1) by omega])

theorem break_stride (p b : ℕ) (a : 2≤p) (d : 0<b) : ¬Free (p+p*b) := by
  obtain ⟨r,rfl⟩ : ∃ r, p=r+1 := ⟨p-1,by omega⟩
  obtain ⟨t,rfl⟩ : ∃ t, b=t+1 := ⟨b-1,by omega⟩
  rw [Free,show r+1+(r+1)*(t+1)-1=r+1+((r+1)*t+r) by rw [Nat.mul_succ];omega]
  exact interrupt 0 _ r (by omega) (by rw [zero_add];exact Flow40.wraps r t)

theorem no_stride (h : Stable I) (g : Between I J) (c : x∈cut J)
    {d : Grid} {i : Fin 2} (a : 0<d i) :
    x+(2*x i+1) • d ∉ cut J := by
  intro z
  have e := cut_free h g z
  have b : 0<x i := by
    fin_cases i
    · exact c.1
    exact c.2.1
  have f : Free (2*(x+(2*x i+1) • d) i+1) := by
    fin_cases i
    · exact e.1
    exact e.2
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    show 2*(x i+(2*x i+1)*d i)+1=2*x i+1+(2*x i+1)*(2*d i) by ring] at f
  exact break_stride _ _ (by omega) (by omega) f

end New18.Room.Flow42
#print axioms New18.Room.Flow42.cut_free
#print axioms New18.Room.Flow42.break_stride
#print axioms New18.Room.Flow42.no_stride
