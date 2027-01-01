import NineRoute
/-! The 19 equations alone make the spare port at the trial entry invisible
from a clean launch when M = K. -/
set_option autoImplicit false
namespace TM16.Port
open ZeroStart TM16.Nine
variable {σ : Type} {P : Rules σ} {q : Labels σ} {c : Code}

def Clean (c : Code) (s : Gate) (l r : Bits) : Prop :=
  (s = .b → front l = !c.w) ∧ (s = .entry → front r = !c.w)

theorem preserve {s j : Gate} {w d : Bool} {l r : Bits}
    (ok : Clean c s l r) (eq : spec c s (front r) = some (w,d,j)) :
    Clean c j (if d then w::l else l.tail) (if d then r.tail else front l::w::r.tail) := by
  have stale := ok.1
  cases s <;> simp only [spec] at eq <;> split at eq <;> try simp only [Option.some.injEq, Prod.mk.injEq] at eq
  all_goals first | contradiction | rcases eq with ⟨rfl,rfl,rfl⟩
  all_goals simp [Clean,front] at stale ⊢
  exact stale

theorem cleanStep (h : Bare P q c) (mk : q.m=q.k) (s : Gate) (l r : Bits)
    (ok : Clean c s l r) :
    ∃ j u v, tick P ⟨port q s,l,r⟩ = some ⟨port q j,u,v⟩ ∧ Clean c j u v := by
  have h1 := aliases h 8 6 mk
  have wv : c.w = c.v := by simpa [same,twin] using h1
  have hf := forced h s (front r)
  cases he : spec c s (front r) with
  | some a =>
    obtain ⟨w,d,j⟩ := a
    have act : P (port q s) (front r) = some (w,d,port q j) := by
      simpa [he,conforms] using hf
    refine ⟨j,_,_,?_,preserve ok he⟩
    cases d <;> simp [tick,act,swing]
  | none =>
    rcases openCell _ _ he with ⟨rfl,e⟩ | ⟨rfl,e⟩ | ⟨rfl,e⟩
    · have hbad := e.symm.trans (ok.2 rfl)
      cases hb : c.w <;> simp [hb] at hbad
    · have ee := e.trans wv
      refine ⟨.n,c.w::l,r.tail,?_,by simp [Clean]⟩
      change (P q.m (front r)).map (swing l r) = _
      rw [mk,ee,h.enterNext]
      rfl
    · have hh := h.reenter
      rw [mk,wv] at hh
      refine ⟨.g,l.tail,front l::(!c.v)::r.tail,?_,by simp [Clean]⟩
      change (P q.k (front r)).map (swing l r) = _
      rw [e,hh]
      rfl

/-- Extra control states cannot make an exit usable here. -/
theorem trap (h : Bare P q c) (mk : q.m=q.k) (s : Gate) (l r : Bits)
    (ok : Clean c s l r) (n : ℕ) : ¬ Stops (tick P) ⟨port q s,l,r⟩ n := by
  induction n generalizing s l r with
  | zero =>
    obtain ⟨j,u,v,step,_⟩ := cleanStep h mk s l r ok
    rintro ⟨z,hz,hn⟩
    have eq : z = ⟨port q s,l,r⟩ := (Option.some.inj hz).symm
    rw [eq,step] at hn
    contradiction
  | succ n ih =>
    obtain ⟨j,u,v,step,good⟩ := cleanStep h mk s l r ok
    intro stop
    have first : iter (tick P) ⟨port q s,l,r⟩ 1 = some ⟨port q j,u,v⟩ := step
    have rest := (stop_split first stop).2
    rw [Nat.add_sub_cancel] at rest
    exact ih j u v good rest

end TM16.Port
#print axioms TM16.Port.trap
