from core import *
hs=[h for *_,h,last in obs]
val=sum((p+4)<<(4*i)for i,p in enumerate(hs))
fst=sum(hs.index(i-4)<<(11*i)for i in range(15))
s="""import Decode106
/-! A normal transcript visits exactly fifteen positions. The first
visit to each of them fixes the visible initial tape, up to global
complement and reflection. -/
set_option autoImplicit false
set_option maxHeartbeats 95000000
set_option maxRecDepth 60000
namespace R106
def whereAt (j : ℕ) : ℤ := (j : ℤ)-4
def loc (i : ℕ) : ℤ := whereAt ((VAL >>> (4*i))%16)
def arrival (j : ℕ) := (FST >>> (11*j))%2048
def orient (rev : Bool) (x : ℤ) := if rev then -x else x
def walk (rev : Bool) := if rev then left else right
def initBit (a : Bool) (j : ℕ) := a ^^ (j==11 || j==13)
def Layout (x : ℤ → Bool) (a rev : Bool) :=
  ∀ j, j<15 → x (orient rev (whereAt j))=initBit a j

theorem route : loc 0=0 ∧ ∀ i : Fin 1433,
    loc (i.val+1)=loc i.val+sign (bit right (edge i.val)) ∧
    sign (bit left (edge i.val)) = -sign (bit right (edge i.val)) ∧
    bit full (edge i.val)=true := by decide +kernel

theorem mapOK : ∀ j : Fin 15,
    let n := arrival j.val
    n≤1433 ∧ loc n=whereAt j.val ∧ state n≠1 ∧ state n≠11 ∧
    (edge n%2==1)=(j.val==11 || j.val==13) ∧
    ∀ i : Fin n, loc i.val ≠ loc n := by decide +kernel

variable {u : Log} {rev : Bool}
theorem path (h : Agrees u full (walk rev)) (i : ℕ) (l : i≤1433) :
    u.pos i=orient rev (loc i) := by
  induction i with
  | zero => rw [u.origin,route.1];cases rev <;> rfl
  | succ i ih =>
    have g : loc (i+1)=loc i+sign (bit right (edge i)) ∧
        sign (bit left (edge i)) = -sign (bit right (edge i)) ∧
        bit full (edge i)=true := route.2 ⟨i,by omega⟩
    rw [u.step i (by omega),ih (by omega),h _ (small i) g.2.2,g.1]
    cases rev with
    | false => rfl
    | true =>
      change -loc i + sign (bit left (edge i)) = -(loc i + sign (bit right (edge i)))
      rw [g.2.1];omega

theorem initial (h : Agrees u full (walk rev)) :
    Layout (u.tape 0) (u.color 0) rev := by
  intro j l
  have a : arrival j≤1433 ∧ loc (arrival j)=whereAt j ∧
      state (arrival j)≠1 ∧ state (arrival j)≠11 ∧
      (edge (arrival j)%2==1)=(j==11 || j==13) ∧
      ∀ i : Fin (arrival j), loc i.val ≠ loc (arrival j) := mapOK ⟨j,l⟩
  obtain ⟨t,b,c,d,e,f⟩ := a
  have z : Fresh u (arrival j) := by
    intro i g w
    have n : loc i ≠ loc (arrival j) := f ⟨i,g⟩
    rw [path h _ t,path h _ (by omega)] at w
    cases rev <;> simp [orient] at w <;> exact n w.symm
  have r : Normal u := by cases rev <;> [exact Or.inl h;exact Or.inr h]
  have read := untouched t z
  rw [path h _ t,b,palette r _ (stateLt _),e] at read
  simpa [color,c,d,initBit] using read

theorem recover {m : Machine} (t : Control m) (few : ¬Many (t.tape 0) 456) :
    ∃ a b rev, m=model a b (walk rev) ∧ Layout (t.tape 0) a rev := by
  have h := sparse t.log few
  refine ⟨t.log.color 0,t.log.color 1,?_⟩
  rcases h with g|g
  · exact ⟨false,decode t.fits (.inl g) g,initial (rev:=false) g⟩
  · exact ⟨true,decode t.fits (.inr g) g,initial (rev:=true) g⟩
end R106
#print axioms R106.recover
""".replace('VAL',str(val)).replace('FST',str(fst))
(dest/'Map106.lean').write_bytes(s.encode())
