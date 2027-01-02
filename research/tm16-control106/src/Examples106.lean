import Map106
import Sharp106
/-! Completeness on arbitrary sparse tapes. Outside the visited window
the initial tape is irrelevant. Each of the eight distinct tables has
a finite witness. On the original input exactly two survive. -/
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 280000000
namespace R106
def back (a : Bool) : Bits := [a,a,a,a]
def fore (a : Bool) : Bits := [a,a,a,a,a,a,a,!a,a,!a,a]
def ls (a rev : Bool) := if rev then (fore a).tail else back a
def rs (a rev : Bool) := if rev then a::back a else fore a
def setup (a rev : Bool) := cells (ls a rev) (rs a rev)
def candidate (a b rev : Bool) := model a b (walk rev)
def Plays (m : Machine) (x : Tape) := ∃ t : Control m, t.tape 0=x

theorem examples : ∀ a b rev, scan (candidate a b rev) (ls a rev) (rs a rev) 0 1433=true := by
  decide +kernel

theorem unique {a b r c d s : Bool} (e : candidate a b r=candidate c d s) :
    a=c ∧ b=d ∧ r=s := by
  have h : ∀ a b r c d s, candidate a b r 0 false=candidate c d s 0 false →
      candidate a b r 7 false=candidate c d s 7 false → a=c ∧ b=d ∧ r=s := by
    decide +kernel
  exact h a b r c d s (by rw [e]) (by rw [e])

theorem chart (a r : Bool) : Layout (setup a r) a r := by
  have h : ∀ a r, ∀ j : Fin 15, setup a r (orient r (whereAt j))=initBit a j := by
    decide +kernel
  exact fun j l => h _ _ ⟨j,l⟩

theorem track {a b r : Bool} (t : Control (candidate a b r)) :
    Agrees t.log full (walk r) := by
  have h : ∀ a b r, ∀ j : Fin 32, ∀ v, bit full j=true →
      result (candidate a b r (idx (j.val/2)) v)=target j →
      mv (candidate a b r (idx (j.val/2)) v)=bit (walk r) j := by decide +kernel
  intro j l g
  exact h a b r ⟨j,l⟩ _ g (t.fits j l).1

theorem extend {m : Machine} (t : Control m) {x : Tape}
    (h : ∀ i, i≤1433 → t.tape 0 (t.pos i)=x (t.pos i)) : Plays m x := by
  let u (i : ℕ) (z : ℤ) := if t.tape 0 z=x z then t.tape i z else x z
  have p (i) (l : i≤1433) : u i (t.pos i)=t.tape i (t.pos i) := ite_eq_left (h i l)
  refine ⟨⟨t.pos,u,t.origin,?_,?_⟩,?_⟩
  · intro i l
    obtain ⟨w,d,f,r,c⟩ := t.moves i l
    rw [p i (by omega)]
    refine ⟨w,d,f,r,?_⟩
    intro z
    by_cases a : z=t.pos i
    · subst z;simp [u,h i (by omega),c]
    · simp [u,c,a]
  · rw [p _ le_rfl];exact t.stop
  · change u 0=x
    funext z;simp [u]

theorem realize (a b r : Bool) {x : Tape} (h : Layout x a r) :
    Plays (candidate a b r) x := by
  obtain ⟨t,f⟩ := plays (examples a b r)
  apply extend t
  intro i l
  have visits : ∀ i : Fin 1434, ∃ j : Fin 15, loc i.val=whereAt j := by decide +kernel
  obtain ⟨j,e⟩ : ∃ j : Fin 15, loc i=whereAt j := visits ⟨i,by omega⟩
  have g : t.pos i=orient r (loc i) := path (track t) _ l
  rw [f,g,e]
  exact (chart a r _ j.isLt).trans (h _ j.isLt).symm

theorem classify (m : Machine) (x : Tape) (few : ¬Many x 456) :
    Plays m x ↔ ∃ a b r, m=candidate a b r ∧ Layout x a r := by
  constructor
  · rintro ⟨t,rfl⟩;exact recover t few
  · rintro ⟨a,b,r,rfl,l⟩;exact realize a b r l

def input (z : ℤ) := z==7 || z==9
theorem two (m : Machine) :
    Plays m input ↔ m=candidate false false false ∨ m=candidate false true false := by
  have few : ¬Many input 456 := by
    intro big
    have s : ∀ i, input i=true → i∈([7,9] : List ℤ) := by simp [input]
    have v := sizeLimit s big
    exact absurd v (by decide)
  have char : ∀ a r, input (orient r (whereAt 4))=initBit a 4 →
      input (orient r (whereAt 11))=initBit a 11 → a=false ∧ r=false := by decide +kernel
  have good : Layout input false false := by
    have f : ∀ j : Fin 15, input (orient false (whereAt j))=initBit false j := by decide +kernel
    exact fun j l => f ⟨j,l⟩
  rw [classify m input few]
  constructor
  · rintro ⟨a,b,r,rfl,h⟩
    obtain ⟨rfl,rfl⟩ := char a r (h 4 (by decide)) (h 11 (by decide))
    cases b <;> simp
  · rintro (rfl|rfl)
    · exact ⟨_,_,_,rfl,good⟩
    · exact ⟨_,_,_,rfl,good⟩
end R106
#print axioms R106.unique
#print axioms R106.classify
#print axioms R106.two
