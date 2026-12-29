import RelaySeed
/-! A control-state invariant for Relay17 with at most one initial mark.
The two right-neighbour bits matter in D, J and P. Other clauses
only count marks on either side of the head. -/
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace TM17.Relay.Sparse

def Good (s : Fin 17) (h l r a b : ℕ) : Prop :=
  l+h+r≤1 ∨ match s with
  | 0 => h+r≤1
  | 3 | 15 => l+h+a=0
  | 6 | 14 => l+h≤1
  | 7 | 16 => l+h=0
  | 9 => l+h+a+b=0
  | 10 => h+r=0
  | 13 => h+r=0 ∨ (l≤1 ∧ h+r≤1)
  | _ => False

def Holds (s : Fin 17) (x : Bool) (w : Move 17) : Prop :=
  if w.2.1 then
    ∀ l r a b c, Good s x.toNat l (r+a) a b → Good w.2.2 a (l+w.1.toNat) r b c
  else
    ∀ l r a b d, Good s x.toNat (l+d) r a b → Good w.2.2 d l (r+w.1.toNat) w.1.toNat a

theorem casesTable (s : Fin 17) (x : Bool) :
    ∃ w, act table s x=some w ∧ Holds s x w := by
  match s,x with
  | 0,false =>
    refine ⟨(true,true,0),rfl,?_⟩
    simp [Holds,Good]
    intros; omega
  | 0,true =>
    refine ⟨(true,true,10),rfl,?_⟩
    simp [Holds,Good]
    intros; omega
  | 1,false =>
    refine ⟨(false,false,12),rfl,?_⟩
    simp [Holds,Good]

  | 1,true =>
    refine ⟨(false,true,1),rfl,?_⟩
    simp [Holds,Good]
    intros; omega
  | 2,false =>
    refine ⟨(false,true,4),rfl,?_⟩
    simp [Holds,Good]
    intros; omega
  | 2,true =>
    refine ⟨(true,true,2),rfl,?_⟩
    simp [Holds,Good]
    intros; omega
  | 3,false =>
    refine ⟨(false,true,16),rfl,?_⟩
    simp [Holds,Good]
    intros; omega
  | 3,true =>
    refine ⟨(true,true,2),rfl,?_⟩
    simp [Holds,Good]
    intros; omega
  | 4,false =>
    refine ⟨(false,false,4),rfl,?_⟩
    simp [Holds,Good]

  | 4,true =>
    refine ⟨(true,false,15),rfl,?_⟩
    simp [Holds,Good]
    intros; omega
  | 5,false =>
    refine ⟨(false,true,5),rfl,?_⟩
    simp [Holds,Good]
    intros; omega
  | 5,true =>
    refine ⟨(true,false,12),rfl,?_⟩
    simp [Holds,Good]
    intros; omega
  | 6,false =>
    refine ⟨(false,false,6),rfl,?_⟩
    simp [Holds,Good]

  | 6,true =>
    refine ⟨(true,false,7),rfl,?_⟩
    simp [Holds,Good]
    intros; omega
  | 7,false =>
    refine ⟨(false,false,7),rfl,?_⟩
    simp [Holds,Good]

  | 7,true =>
    refine ⟨(false,false,8),rfl,?_⟩
    simp [Holds,Good]
    intros; omega
  | 8,false =>
    refine ⟨(false,true,0),rfl,?_⟩
    simp [Holds,Good]
    intros; omega
  | 8,true =>
    refine ⟨(true,true,11),rfl,?_⟩
    simp [Holds,Good]
    intros; omega
  | 9,false =>
    refine ⟨(false,true,3),rfl,?_⟩
    simp [Holds,Good]
    intros; omega
  | 9,true =>
    refine ⟨(false,true,14),rfl,?_⟩
    simp [Holds,Good]
    intros; omega
  | 10,false =>
    refine ⟨(true,true,13),rfl,?_⟩
    simp [Holds,Good]
    intros; omega
  | 10,true =>
    refine ⟨(true,true,3),rfl,?_⟩
    simp [Holds,Good]
    intros; omega
  | 11,false =>
    refine ⟨(false,true,11),rfl,?_⟩
    simp [Holds,Good]
    intros; omega
  | 11,true =>
    refine ⟨(true,true,5),rfl,?_⟩
    simp [Holds,Good]
    intros; omega
  | 12,false =>
    refine ⟨(true,false,6),rfl,?_⟩
    simp [Holds,Good]
    intros; omega
  | 12,true =>
    refine ⟨(true,true,1),rfl,?_⟩
    simp [Holds,Good]
    intros; omega
  | 13,false =>
    refine ⟨(false,true,13),rfl,?_⟩
    simp [Holds,Good]
    intros; omega
  | 13,true =>
    refine ⟨(false,true,1),rfl,?_⟩
    simp [Holds,Good]
    intros; omega
  | 14,false =>
    refine ⟨(true,false,14),rfl,?_⟩
    simp [Holds,Good]
    intros; omega
  | 14,true =>
    refine ⟨(false,false,15),rfl,?_⟩
    simp [Holds,Good]
    intros; omega
  | 15,false =>
    refine ⟨(false,false,9),rfl,?_⟩
    simp [Holds,Good]

  | 15,true =>
    refine ⟨(true,false,15),rfl,?_⟩
    simp [Holds,Good]
    intros; omega
  | 16,false =>
    refine ⟨(true,false,14),rfl,?_⟩
    simp [Holds,Good]
    intros; omega
  | 16,true =>
    refine ⟨(true,true,11),rfl,?_⟩
    simp [Holds,Good]
    intros; omega

  | ⟨n+17,h⟩,_ => omega

abbrev marks (l : Bits) := l.count true
abbrev bit (l : Bits) (i : ℕ) := (l[i]?.getD false).toNat

theorem decomp (l : Bits) : marks l = marks l.tail + bit l 0 := by
  cases l with
  | nil => rfl
  | cons x l =>
    cases x <;> simp [marks,bit]

def Safe (x : Tape 17) :=
  Good x.s x.here.toNat (marks x.left) (marks x.right) (bit x.right 0) (bit x.right 1)

theorem preserved {x : Tape 17} {w : Move 17} (h : Safe x) (v : Holds x.s x.here w) :
    Safe (moveTape x w) := by
  obtain ⟨s,l,t,r⟩ := x
  obtain ⟨z,d,y⟩ := w
  change Good s t.toNat (marks l) (marks r) (bit r 0) (bit r 1) at h
  cases d with
  | false =>
    rw [decomp l] at h
    change Good y (bit l 0) (marks l.tail) (marks (z::r)) z.toNat (bit r 0)
    rw [decomp (z::r)]
    exact v _ _ _ _ _ h
  | true =>
    rw [decomp r] at h
    change Good y (bit r 0) (marks (z::l)) (marks r.tail) (bit r.tail 0) (bit r.tail 1)
    rw [decomp (z::l)]
    have eq : bit r.tail 0 = bit r 1 := by unfold bit;rw [List.getElem?_tail]
    rw [eq]
    exact v _ _ _ _ _ h

theorem forever {x : Tape 17} (h : Safe x) (t : ℕ) :
    ∃ y, Safe y ∧ run table (view x) t=some (view y) := by
  induction t with
  | zero => exact ⟨x,h,rfl⟩
  | succ t ih =>
    obtain ⟨y,u,g⟩ := ih
    obtain ⟨w,a,v⟩ := casesTable y.s y.here
    have f : Go table 1 y (moveTape y w) := by
      change (act table y.s y.here).map (moveTape y) = _
      rw [a]
      rfl
    refine ⟨_,preserved u v,?_⟩
    rw [run_add,g]
    exact iterate_sound f

end TM17.Relay.Sparse
#print axioms TM17.Relay.Sparse.casesTable
#print axioms TM17.Relay.Sparse.forever
