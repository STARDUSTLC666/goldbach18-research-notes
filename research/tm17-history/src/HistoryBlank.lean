import HistoryReal
/-! No preparation on a blank tape can join this particular family
of traces. The two required marks already conflict after step one. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace TM17.Next.History
open Touch

def pairM : Tape 17 := ⟨12,[],false,[false]⟩
def pairB : Tape 17 := ⟨1,[false],false,[]⟩

def steady (r : Bool) (x : Tape 17) : Prop :=
  (x.here=false ∧ x.right=[] ∧ (x.s=0 ∨ x.s=5 ∨ x.s=9 ∨ x.s=11 ∨ x.s=13)) ∨
  (x.here=false ∧ x.left=[] ∧ (x.s=7 ∨ x.s=14)) ∨
  (r=false ∧ (x=pairM ∨ x=pairB))

instance (r : Bool) (x : Tape 17) : Decidable (steady r x) := by unfold steady;infer_instance

def tapeAt (q r : Bool) (s : Fin 17) (n : ℕ) : Tape 17 :=
  (iterate (variant q r) (vacant s) n).getD (vacant s)

def clear (x : Tape 17) : Prop := (view x).2 (-26)=false ∨ (view x).2 1=false
instance (x : Tape 17) : Decidable (clear x) := by unfold clear;infer_instance

theorem first : ∀ q r s (n : Fin 5),
    Go (variant q r) n.val (vacant s) (tapeAt q r s n.val) ∧
    clear (tapeAt q r s n.val) ∧ (n.val=4 → steady r (tapeAt q r s n.val)) := by
  unfold Go
  decide +kernel

theorem safe {r : Bool} {x : Tape 17} (h : steady r x) : clear x := by
  rcases h with ⟨_,d,_⟩|⟨_,d,_⟩|⟨_,rfl|rfl⟩
  · right
    change x.right[0]?.getD false=false
    rw [d]
    rfl
  · left
    change x.left[25]?.getD false=false
    rw [d]
    rfl
  · exact .inl rfl
  exact .inr rfl

theorem persists (q : Bool) {r : Bool} {x : Tape 17} (h : steady r x) :
    ∃ y, Go (variant q r) 1 x y ∧ steady r y := by
  rcases x with ⟨s,l,b,v⟩
  simp only [steady] at h
  rcases h with ⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩|⟨rfl,h⟩
  · rcases h with rfl|rfl|rfl|rfl|rfl
    · exact ⟨R 0 (true::l) [],rfl,.inl ⟨rfl,rfl,.inl rfl⟩⟩
    · exact ⟨R 5 (true::l) [],rfl,.inl ⟨rfl,rfl,.inr (.inl rfl)⟩⟩
    · exact ⟨R 9 (false::l) [],rfl,.inl ⟨rfl,rfl,.inr (.inr (.inl rfl))⟩⟩
    · exact ⟨R 11 (false::l) [],rfl,.inl ⟨rfl,rfl,.inr (.inr (.inr (.inl rfl)))⟩⟩
    · exact ⟨R 13 (true::l) [],rfl,.inl ⟨rfl,rfl,.inr (.inr (.inr (.inr rfl)))⟩⟩
  · rcases h with rfl|rfl
    · exact ⟨L 7 [] (false::v),rfl,.inr (.inl ⟨rfl,rfl,.inl rfl⟩)⟩
    · exact ⟨L 14 [] (true::v),rfl,.inr (.inl ⟨rfl,rfl,.inr rfl⟩)⟩
  rcases h with h|h
  · rw [h]
    exact ⟨pairB,rfl,.inr (.inr ⟨rfl,.inr rfl⟩)⟩
  rw [h]
  exact ⟨pairM,rfl,.inr (.inr ⟨rfl,.inl rfl⟩)⟩

theorem quiet (q r : Bool) (s : Fin 17) (n : ℕ) :
    ∃ y, run (variant q r) (blank s) n=some (view y) ∧ clear y := by
  rw [←view_vacant]
  by_cases e : n<5
  · obtain ⟨g,h,_⟩ := first q r s ⟨n,e⟩
    exact ⟨_,iterate_sound g,h⟩
  have tail (u : ℕ) : ∃ y, Go (variant q r) (4+u) (vacant s) y ∧ steady r y := by
    induction u with
    | zero =>
      obtain ⟨g,_,h⟩ := first q r s 4
      exact ⟨_,g,h rfl⟩
    | succ u ih =>
      obtain ⟨x,g,h⟩ := ih
      obtain ⟨y,b,t⟩ := persists q h
      exact ⟨y,g.plus b,t⟩
  rw [show n=4+(n-4) by omega]
  obtain ⟨y,g,h⟩ := tail (n-4)
  exact ⟨_,iterate_sound g,safe h⟩

variable {k : ℕ} {M : Machine k} {f : Slot → Fin k} {offset : ℕ}

theorem transfer {g : Fin 17 → Fin k} {T : Machine 17}
    (e : ∀ j b, act M (g j) b=(act T j b).map (mapped g)) (x : Config 17) (t : ℕ) :
    run M (recode g x) t=(run T x t).map (recode g) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_add,run_add T,ih]
    cases run T x t with
    | none => rfl
    | some y =>
      change (act M (g y.1) (y.2 0)).map (paint y.2)=
        ((act T y.1 (y.2 0)).map (paint y.2)).map (recode g)
      rw [e]
      cases act T y.1 (y.2 0) <;> rfl

def early : Config 17 := paint initial.2 (op (key initial))
theorem noBoot (s : Fin k) (le : k≤17) : ¬Redirects M f (blank s) offset := by
  intro h
  obtain ⟨_,bij,q,r,_,e⟩ := classify h le
  obtain ⟨i,rfl⟩ := bij.2 s
  have g := h 0 initial early rfl rfl (by decide +kernel) (by decide +kernel)
  change run M (recode (f ∘ basis) (blank i)) (offset+1)=_ at g
  obtain ⟨y,a,v⟩ := quiet q r i (offset+1)
  rw [transfer (g:=f ∘ basis) e,a,Option.map_some] at g
  have u := congrArg Prod.snd (Option.some.inj g)
  change (view y).2=early.2 at u
  unfold clear at v
  rw [u] at v
  exact (show ¬(early.2 (-26)=false ∨ early.2 1=false) by decide +kernel) v

end TM17.Next.History
#print axioms TM17.Next.History.quiet
#print axioms TM17.Next.History.noBoot
