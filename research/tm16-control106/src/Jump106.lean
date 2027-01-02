import Frame106
/-! The sweeping case. The fresh frontier advances by one cell in
either one step or three. Only the immediately preceding bit matters. -/
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000
namespace R106.Flow
open ZeroStart Pair106
def dest (j : ℕ) : ℕ :=
  match j with
  | 0 => 0 | 1 => 2 | 2 => 10 | 3 => 1 | 4 => 12 | 5 => 2
  | 6 => 0 | 7 => 14 | 8 => 9 | 9 => 14 | 10 => 5 | 11 => 12
  | 12 => 7 | 13 => 6 | 14 => 8 | 15 => 7 | 16 => 1 | 17 => 11
  | 18 => 9 | 19 => 14 | 20 => 0 | 21 => 3 | 22 => 5 | 23 => 11
  | 24 => 2 | 25 => 6 | 26 => 0 | 27 => 2 | 28 => 15 | 29 => 14
  | 30 => 4 | _ => 13

def col (u : Log) (s : ℕ) (b : Bool) := 2*s+(u.color s ^^ b).toNat
def onward (u : Log) (d : Bool) := ∀ j, j<32 → bit common j=true → u.dir j=d
def backward (j : ℕ) := j=6 ∨ j=7 ∨ j=9 ∨ j=27
def place (j : ℕ) (x : Tape) : Infer105.Frame := (idx j,x)
def slide (x : Tape) (w d : Bool) : Tape := fun i =>
  let z := i+sign d
  if z=0 then w else x z
def prev (x : Tape) (d : Bool) := x (-sign d)

variable {m : Machine} {u : Log} {d : Bool} {j s : ℕ}
theorem colID (u : Log) (s : ℕ) (b : Bool) :
    col u s b/2=s ∧ (u.color s ^^ (col u s b%2==1))=b ∧
    (col u s b=s*2 ∨ col u s b=s*2+1) := by
  unfold col
  cases u.color s <;> cases b <;> simp [Nat.mul_comm] <;> omega

theorem instruction (h : Fits m u) (l : s<16) (b : Bool)
    (e : col u s b=j) : m (idx s) b =
      if j=26 then none else some (u.put j,u.dir j,idx (dest j)) := by
  obtain ⟨a,c,f⟩ := colID u s b
  rw [e] at a c f
  have small : j<32 := by omega
  have p := h j small
  change result (m _ _)=_ ∧ wr (m _ _)=_ ∧ mv (m _ _)=_ at p
  rw [a,c] at p
  have facts : ∀ i : Fin 32, target i=if i.val=26 then 0 else dest i+1 := by decide +kernel
  have t : target j=if j=26 then 0 else dest j+1 := facts ⟨j,small⟩
  rw [t] at p
  cases g : m (idx s) b with
  | none =>
    rw [g] at p
    split
    · rfl
    · rename_i n
      simp [n,result] at p
  | some z =>
    obtain ⟨w,r,q⟩ := z
    rw [g] at p
    split
    · rename_i y
      simp [y,result] at p
    · rename_i y
      simp only [result,wr,mv,ite_eq_right y,Nat.add_right_cancel_iff] at p
      rw [←p.1,←p.2.1,←p.2.2]
      simp [idx,Nat.mod_eq_of_lt q.isLt]

theorem move (h : Fits m u) (l : s<16) {x : Tape} (a : col u s (x 0)=j)
    (ne : j≠26) (g : u.dir j=d) :
    Infer105.step m (place s x)=some (place (dest j) (slide x (u.put j) d)) := by
  simp only [Infer105.step,place,instruction h l _ a,ite_eq_right ne,g,Option.map_some]
  rfl

theorem behind {x : Tape} (f : clearSide d x) (w : Bool) :
    clearSide d (slide x w d) ∧ prev (slide x w d) d=w := by
  constructor
  · intro i l
    unfold slide
    cases d
    · change i ≤ 0 at l
      rw [show sign false=(-1) by rfl,ite_eq_right (by omega : i+(-1)≠0)]
      exact f _ (show i+(-1) ≤ 0 by omega)
    · change 0 ≤ i at l
      rw [show sign true=1 by rfl,ite_eq_right (by omega : i+1≠0)]
      exact f _ (show 0 ≤ i+1 by omega)
  · simp [prev,slide]

theorem twice (x : Tape) (d a b : Bool) :
    slide x a (!d) 0=prev x d ∧ slide (slide x a (!d)) b d 0=a ∧
    (clearSide d x → clearSide d (slide (slide (slide x a (!d)) b d) a d)) := by
  cases d <;> refine ⟨rfl,rfl,?_⟩ <;> intro f i l
  · change i ≤ 0 at l
    change (if i-1=0 then a else if i-1-1=0 then b else
      if i-1-1+1=0 then a else x (i-1-1+1))=false
    split_ifs <;> first | omega | exact f _ (show i-1-1+1 ≤ 0 by omega)
  · change 0 ≤ i at l
    change (if i+1=0 then a else if i+1+1=0 then b else
      if i+1+1-1=0 then a else x (i+1+1-1))=false
    split_ifs <;> first | omega | exact f _ (show 0 ≤ i+1+1-1 by omega)

theorem triple (x : Tape) (d a b c : Bool) (f : clearSide d x) :
    clearSide d (slide (slide (slide x a (!d)) b d) c d) ∧
    prev (slide (slide (slide x a (!d)) b d) c d) d=c := by
  have z := (twice x d a b).2.2 f
  constructor
  · intro i l
    have ne : i+sign d≠0 := by cases d <;> simp [sign] at l ⊢ <;> omega
    have p := z i l
    unfold slide at p ⊢
    rw [ite_eq_right ne] at p ⊢
    exact p
  · simp [prev,slide]

theorem back (p : onward u d) (l : j<32) (a : j≠26) (r : u.dir j≠d) : backward j := by
  have h : ∀ i : Fin 32, i.val≠26 → bit common i=false → backward i := by
    unfold backward;decide +kernel
  apply h ⟨j,l⟩ a
  exact Bool.eq_false_iff.mpr (fun b => r (p j l b))

theorem forwardAfter (p : onward u d) (a : backward j) (b c : Bool) :
    let k := col u (dest j) b
    let l := col u (dest k) c
    k≠26 ∧ u.dir k=d ∧ l≠26 ∧ u.dir l=d := by
  have h : ∀ i : Fin 32, backward i → ∀ x y : Bool,
      let k := 2*dest i+x.toNat
      let l := 2*dest k+y.toNat
      k<32 ∧ k≠26 ∧ bit common k=true ∧ l<32 ∧ l≠26 ∧ bit common l=true := by
    unfold backward;decide +kernel
  have small : j<32 := by unfold backward at a;omega
  obtain ⟨e,f,g,r,s,t⟩ := h ⟨j,small⟩ a (u.color (dest j) ^^ b)
    (u.color (dest (col u (dest j) b)) ^^ c)
  exact ⟨f,p _ e g,s,p _ r t⟩

theorem destLt (i : ℕ) : dest i<16 := by
  have h : ∀ j : Fin 32, dest j<16 := by decide +kernel
  by_cases l : i<32
  · exact h ⟨i,l⟩
  · unfold dest;split <;> omega
end R106.Flow
#print axioms R106.Flow.instruction
