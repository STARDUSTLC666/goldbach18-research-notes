import TimeWord
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace New18.Room.Time32
open Orbit31

def Rise (x y : Conf) :=
  mass x < mass y ∨ mass x = mass y ∧
  ((here x).1 < (here y).1 ∨ (here x).1=(here y).1 ∧
  ((here y).2 < (here x).2 ∨ (here x).2=(here y).2 ∧
  x.h=true ∧ (y.h=false ∨ x.l.length < y.l.length)))

def Wide (m : ℕ) (x : Conf) := x.l.length+x.r.length+1 ≤ m
def phase (m : ℕ) (x : Conf) := if x.h then x.l.length else m+1
def score (m : ℕ) (x : Conf) :=
  ((mass x*(m+2)+(here x).1)*(m+2)+(m-(here x).2))*(m+2)+phase m x

lemma small_norm (l : Tape) : (norm l).length ≤ l.length := by
  induction l with
  | nil => exact le_rfl
  | cons b l ih =>
    change (push b (norm l)).length ≤ l.length+1
    cases b <;> cases e : norm l <;> simp [push,e] at ih ⊢ <;> omega

lemma small_marks (l : Tape) : marks l ≤ l.length := by
  induction l with
  | nil => exact le_rfl
  | cons b l ih => cases b <;> simp <;> omega

lemma Wide.bounds {m : ℕ} {x : Conf} (h : Wide m x) :
    mass x≤m ∧ (here x).1≤m ∧ (here x).2≤m ∧ phase m x<m+2 := by
  unfold Wide at h
  have a := frame_le x.l.tail (x.h::x.r)
  have b := small_marks x.l
  have c := small_marks x.r
  have d := small_marks x.l.tail
  have e := small_norm (false::x.l.tail)
  unfold mass here phase
  cases g : x.h <;> simp [g,size] at a d e ⊢ <;> omega

lemma digit {u v a b n : ℕ} (ha : a<n) (r : u<v ∨ u=v ∧ a<b) :
    u*n+a < v*n+b := by
  rcases r with h|⟨e,g⟩
  · have w := Nat.mul_le_mul_right n h
    rw [Nat.succ_mul] at w
    omega
  rw [e];omega

lemma fill {u a n v : ℕ} (h : u<v) (g : a<n) : u*n+a < v*n := by
  simpa using digit (b:=0) (u:=u) (v:=v) g (.inl h)

lemma Wide.lt {m : ℕ} {x : Conf} (h : Wide m x) : score m x<(m+2)^4 := by
  obtain ⟨a,b,_,d⟩ := h.bounds
  rw [pow_succ,pow_succ,pow_succ,pow_one]
  exact fill (fill (fill (by omega : mass x<m+2) (by omega)) (by omega)) d

lemma Rise.lt {m : ℕ} {x y : Conf} (u : Rise x y) (h : Wide m x) :
    score m x<score m y := by
  obtain ⟨_,b,c,d⟩ := h.bounds
  unfold score
  apply digit d
  rcases u with e|⟨e,f|⟨f,g|⟨g,k,l⟩⟩⟩
  · left;apply digit (by omega);left;exact digit (by omega) (.inl e)
  · left;apply digit (by omega);left;exact digit (by omega) (.inr ⟨e,f⟩)
  · left;rw [e,f];omega
  right
  refine ⟨by rw [e,f,g],?_⟩
  unfold Wide at h
  unfold phase
  cases v : y.h <;> simp [k,v] at l ⊢ <;> omega

end New18.Room.Time32
#print axioms New18.Room.Time32.Wide.lt
#print axioms New18.Room.Time32.Rise.lt
