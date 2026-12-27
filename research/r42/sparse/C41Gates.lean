import BlankRelay
namespace Goldbach18F12.Clean34.Low41
open Ctrl38 Room39 Cell Blank40
variable {k : ℕ} {M : Machine k} {X Y z β s : Fin k} {a i j : Bool}
variable (c : Fresh12Clean M) (S : Setting c X Y z)

def target (t : Node) : Cell → Bool
  | hit _ _ u => t == u
  | _ => false

def startsY (p x u w : Cell) : Bool :=
  target .Y p || target .Y x || target .Y u || target .Y w

def startsZ (p x u v : Cell) : Bool :=
  target .Z p || target .Z x || target .Z u || target .Z v

def returns (p x u v w : Cell) : Bool :=
  reset p x || reset p u || reset p v || reset p w

def links (u v w : Cell) : Bool := link u || link v || link w

omit c in
theorem from_other {x w : Config k} {n : ℕ} (h : run M x n = some w) (ne : x.1 ≠ w.1) :
    ∃ v : Config k, v.1 ≠ w.1 ∧ ∃ b d, act M v.1 (v.2 0) = some (b,d,w.1) := by
  induction n generalizing w with
  | zero =>
    change some _ = some _ at h
    cases h
    contradiction
  | succ n ih =>
    obtain ⟨v,d,b,f,u,_⟩ := last_move h
    by_cases l : v.1 = w.1
    · rw [←l]
      exact ih f (by rw [l];exact ne)
    exact ⟨v,l,b,d,u⟩

include S

theorem from_Y (boot : reaches M (β,fun _ => false) (pair c.qO 2 2)) :
    ∃ v : Config k, v.1 ≠ Y ∧ ∃ b d, act M v.1 (v.2 0) = some (b,d,Y) := by
  obtain ⟨_,_,e⟩ := S.entry
  obtain ⟨a,⟨x,y,i,m,n,w,_,_,_,f,q,_⟩,_⟩ :=
    shared_column c S.leg boot e S.n S.y
  have dist := separated c S
  have ne : x.1 ≠ Y := by
    rcases i with ⟨rfl,_⟩|⟨_,_,rfl,_⟩|⟨_,_,_,_,rfl,_⟩
    · change β ≠ Y
      intro eq
      subst β
      obtain ⟨m,hm,h⟩ := boot
      cases m with
      | zero => omega
      | succ m =>
        obtain ⟨_,_,_,v,_⟩ := peel h
        change act M Y false = _ at v
        rw [S.dead] at v
        contradiction
    all_goals change c.qO ≠ Y;grind
  rw [←q]
  exact from_other f (by rw [q];exact ne)

theorem entersY (boot : reaches M (β,fun _ => false) (pair c.qO 2 2)) :
    let g := chart c X Y z
    startsY g.p g.x g.u g.w = true := by
  obtain ⟨v,ne,b,d,f⟩ := from_Y c S boot
  have D := separated c S
  obtain ⟨i,j,e⟩ := S.entry
  have o : (chart c X Y z).o = hit i j .X := (parsed c S).mpr e
  rcases incoming_chart c S (t:=.Y) f with ⟨n,_⟩|⟨_,u,l,g⟩
  · contradiction
  have q : u ≠ .Y := fun h => ne (by rw [←l,h];rfl)
  simp only [arrows,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,o] at g
  simp only [startsY,Bool.or_eq_true]
  rcases g with g|g|⟨_,_,g⟩|⟨_,_,g⟩|⟨_,_,g⟩|g|⟨_,_,g⟩
  · grind
  · grind
  · exact .inl (.inl (.inl (by rw [←g];rfl)))
  · exact .inl (.inl (.inr (by rw [←g];rfl)))
  · exact .inl (.inr (by rw [←g];rfl))
  · grind
  · exact .inr (by rw [←g];rfl)

theorem entersZ :
    let g := chart c X Y z
    startsZ g.p g.x g.u g.v = true := by
  have D := separated c S
  obtain ⟨_,_,h⟩ := S.leg.boundary 2 (by decide)
  obtain ⟨v,ne,b,d,f⟩ := from_other h (by change c.qO ≠ z;grind)
  obtain ⟨i,j,e⟩ := S.entry
  have o : (chart c X Y z).o = hit i j .X := (parsed c S).mpr e
  rcases incoming_chart c S (t:=.Z) f with ⟨n,_⟩|⟨_,u,l,g⟩
  · contradiction
  have q : u ≠ .Z := fun h => ne (by rw [←l,h];rfl)
  simp only [arrows,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,o] at g
  simp only [startsZ,Bool.or_eq_true]
  rcases g with g|g|⟨_,_,g⟩|⟨_,_,g⟩|⟨_,_,g⟩|⟨_,_,g⟩|g
  · grind
  · grind
  · exact .inl (.inl (.inl (by rw [←g];rfl)))
  · exact .inl (.inl (.inr (by rw [←g];rfl)))
  · exact .inl (.inr (by rw [←g];rfl))
  · exact .inr (by rw [←g];rfl)
  · grind

theorem slot {t : Fin k} (h : s ∉ base c) (u : act M s a = some (i,j,t)) :
    s=X ∨ (s=Y ∧ a=true) ∨ (s=z ∧ a=true) := by
  rcases split_all c S s with w|w|w|w|w|w
  · simp [base] at h
    simp [Boot37.inner] at w
    grind
  · exact False.elim (h (by rw [w];simp [base]))
  · exact False.elim (h (by rw [w];simp [base]))
  · exact .inl w
  · cases a
    · rw [w,S.dead] at u
      contradiction
    · exact .inr (.inl ⟨w,rfl⟩)
  · cases a
    · rw [w] at u
      change (M z).1 = _ at u
      rw [S.leg.stop] at u
      contradiction
    · exact .inr (.inr ⟨w,rfl⟩)

theorem reset_match (g : Reset c s a) :
    reset (chart c X Y z).p (encode c X Y z (act M s a)) = true := by
  simp only [chart,reset,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,parsed c S,label]
  rcases g.2 with ⟨d,h⟩|⟨d,h⟩|⟨p,h⟩
  · cases d <;> simp at h <;> grind
  · cases d <;> simp at h <;> grind
  · unfold EraseP at p
    grind

theorem return_links :
    let g := chart c X Y z
    returns g.p g.x g.u g.v g.w = true ∧ links g.u g.v g.w = true := by
  obtain ⟨_,_,e⟩ := S.entry
  obtain ⟨m,hm,t⟩ := (S.leg.rules 2 4 (by decide) (by decide)).2 (by decide)
  cases m with
  | zero => omega
  | succ m =>
    constructor
    · obtain ⟨w,_,_,_,g,_⟩ := return_gate c S.leg (by decide) t
      have u := reset_match c S g
      obtain ⟨b,d,l,f⟩ : ∃ b d l, act M w.1 (w.2 0) = some (b,d,l) := by
        rcases g.2 with ⟨_,m⟩|⟨_,m⟩|⟨_,m⟩ <;> exact ⟨_,_,_,m⟩
      simp only [chart] at u
      rcases slot c S g.1 f with v|⟨v,h⟩|⟨v,h⟩
      · rw [v] at u
        cases a : w.2 0 <;> rw [a] at u <;> simp [chart,returns,u]
      all_goals rw [v,h] at u; simp [chart,returns,u]
    · obtain ⟨w,_,_,_,h,v,i,j,l,f,g⟩ := unit_link c S.leg e t
      have u : link (encode c X Y z (act M w.1 (w.2 0))) = true := by
        rcases g with g|g|g <;> rw [g] at f
        · rw [(parsed c S (t:=.P)).mpr f];rfl
        · rw [(parsed c S (t:=.O)).mpr f];rfl
        · rw [(parsed c S (t:=.X)).mpr f];rfl
      rcases slot c S h f with d|⟨g,b⟩|⟨g,b⟩
      · have z : w.2 0 = true := v.resolve_left (not_not.mpr d)
        rw [d,z] at u
        simp [chart,links,u]
      all_goals rw [g,b] at u; simp [chart,links,u]

end Goldbach18F12.Clean34.Low41
#print axioms Goldbach18F12.Clean34.Low41.entersY
#print axioms Goldbach18F12.Clean34.Low41.entersZ
#print axioms Goldbach18F12.Clean34.Low41.return_links
