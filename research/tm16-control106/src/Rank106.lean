import Jump106
/-! Necessary conditions for a finite stop from a fresh cell.
The height is a bound on remaining steps only under these conditions.
P0 and E1 force two equalities on returning through O0. -/
set_option autoImplicit false
set_option maxHeartbeats 28000000
set_option maxRecDepth 15000
namespace R106.Flow
def cap : ℕ → ℕ
  | 0 | 11 => 15
  | 2 | 5 => 14
  | 12 => 13 | 6 => 12 | 7 => 11 | 8 => 10
  | 1 => 9 | 10 => 8 | 3 => 7 | 4 => 4 | 9 => 3
  | 14 => 2 | 15 => 1 | _ => 0

def live (u : Log) (d : Bool) (s : ℕ) : Prop :=
  let k := u.color 3=true ∧ u.color 10=true
  let i := k ∧ u.color 8=false
  let m := i ∧ u.color 12=true
  u.color 13=false ∧ match s with
    | 0 => m ∧ u.color 0=true
    | 1 => k ∧ u.color 1=false
    | 2 => m ∧ u.color 2=false
    | 3 => u.color 3=true
    | 4 => u.color 15=true ∧ (u.color 4=false ∨ u.dir 9=d)
    | 5 => m ∧ u.color 5=true
    | 6 => i ∧ u.color 6=false
    | 7 => i ∧ u.color 7=false
    | 8 => i
    | 9 => u.color 15=true ∧ u.color 9=true
    | 10 => k
    | 11 => m ∧ u.color 11=false
    | 12 => m
    | 14 => u.color 15=true ∧ u.color 14=false
    | 15 => u.color 15=true
    | _ => True

def Strong (u : Log) (d : Bool) (s t : ℕ) := live u d s ∧ t≤cap s
variable {u : Log} {d : Bool} {s j t : ℕ}

theorem picked (h : col u s false=j) :
    j/2=s ∧ u.color s=(j%2==1) := by
  have ⟨p,q,_⟩ := colID u s false
  rw [h] at p q
  exact ⟨p,by simpa using q⟩

theorem forward (l : j<32) (ne : j≠26) (h : col u s false=j)
    (g : u.dir j=d) (a : Strong u d (dest j) t) : Strong u d s (t+1) := by
  obtain ⟨rfl,p⟩ := picked h
  clear h
  interval_cases j <;> simp [Strong,cap,dest,live] at p g a ne ⊢ <;> grind

theorem links (p : onward u d) (r : u.dir 9≠d) :
    u.put 30=u.color 14 ∧ u.put 9=u.color 15 := by
  have a : Agrees u 4093640511 (if d then common else 512) := by
    intro k hk b
    have f : ∀ z : Fin 32, bit 4093640511 z=true →
        z.val=9 ∨ (bit common z=true ∧ bit 512 z=false) := by decide +kernel
    rcases (show k=9 ∨ (bit common k=true ∧ bit 512 k=false) from f ⟨k,hk⟩ b) with e|⟨i,j⟩
    · subst k
      cases d <;> cases c : u.dir 9 <;> first | decide | exact (r c).elim
    · rw [p k hk i];cases d <;> [exact j.symm;exact i.symm]
  have a1 : Eqn u 46 14 false := by
    apply arc a 360 1
    cases d <;> decide +kernel
  have a2 : Eqn u 25 15 false := by
    apply arc a 361 1
    cases d <;> decide +kernel
  simpa [Eqn,value] using And.intro a1 a2

def backEnd (u : Log) (j : ℕ) (prevBit : Bool) :=
  col u (dest (col u (dest j) prevBit)) (u.put j)

theorem rewind (p : onward u d) (r : u.dir j≠d) (hj : backward j)
    (h : col u s false=j) (v : Bool) (a : Strong u d (dest (backEnd u j v)) t) :
    (s=4 → v=u.put 30) → Strong u d s (t+3) := by
  obtain ⟨rfl,g⟩ := picked h
  clear h
  intro ok
  rcases hj with rfl|rfl|rfl|rfl
  · unfold backEnd col at a
    generalize (u.color (dest 6) ^^ v) = x at a
    generalize (u.color (dest (2*dest 6+x.toNat)) ^^ u.put 6) = y at a
    cases x <;> cases y <;> simp [Strong,live,dest,cap] at a g ⊢ <;> grind
  · unfold backEnd col at a
    generalize (u.color (dest 7) ^^ v) = x at a
    generalize (u.color (dest (2*dest 7+x.toNat)) ^^ u.put 7) = y at a
    cases x <;> cases y <;> simp [Strong,live,dest,cap] at a g ⊢ <;> grind
  · obtain ⟨e,f⟩ := links p r
    have z : backEnd u 9 v=30 := by
      have c : col u (dest 9) v=28 := by
        change 2*14+(u.color 14 ^^ v).toNat=28
        rw [ok (by decide),e,Bool.xor_self];rfl
      unfold backEnd
      rw [c]
      change 2*15+(u.color 15 ^^ u.put 9).toNat=30
      rw [f,Bool.xor_self];rfl
    rw [z] at a
    simp [Strong,dest,live] at a g
    grind
  · have e := a.1.1
    simp at g;grind

theorem initialE (v : Bool) (a : Strong u d (dest (backEnd u 9 v)) t) : t+3≤7 := by
  unfold backEnd col at a
  generalize (u.color (dest 9) ^^ v) = x at a
  generalize (u.color (dest (2*dest 9+x.toNat)) ^^ u.put 9) = y at a
  cases x <;> cases y <;> simp [Strong,dest,cap] at a <;> omega

theorem standard (u : Log) (j : ℕ) (e : dest j=4) : u.put j=u.put 30 := by
  unfold dest at e
  split at e <;> first | contradiction | rfl

end R106.Flow
#print axioms R106.Flow.rewind
