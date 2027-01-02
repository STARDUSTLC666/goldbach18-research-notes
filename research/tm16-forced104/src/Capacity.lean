import Forced
/-! At most one instruction can be unused in the two hundred steps.
If there is such an instruction it is precisely the next read. -/
set_option autoImplicit false
namespace Cut104
variable {n k : ℕ}

def fill (m : Machine n) : Machine n := fun s b =>
  some ((m s b).getD (false,false,s))

theorem filledStep {m : Machine n} {s : Fin n} {b : Bool} {v}
    (h : m s b=some v) : fill m s b=some v := by simp [fill,h]

theorem continueFilled (m : Machine n) (s : Fin n) (x : ℤ → Bool) (w : Word)
    (h : plays m s x w) : ∃ a, plays (fill m) s x (w++[a]) := by
  induction w generalizing s x with
  | nil =>
    generalize e : (m s (x 0)).getD (false,false,s) = v
    obtain ⟨b,d,u⟩ := v
    exact ⟨(b,d),u,by simp [fill,e],True.intro⟩
  | cons a w ih =>
    obtain ⟨q,e,p⟩ := h
    obtain ⟨b,t⟩ := ih _ _ p
    exact ⟨b,q,filledStep e,t⟩

theorem needs16 {m : Machine n} (h : occurs m prefix200) : 16 ≤ n := by
  by_contra! sm
  obtain ⟨s,x,p⟩ := h
  obtain ⟨a,t⟩ := continueFilled m s x _ p
  exact forced16 (liftRule sm.le (fill m))
    ⟨15,false,by simp [liftRule,show ¬(15:ℕ)<n by omega]⟩ a ⟨_,_,liftPlays sm.le _ _ _ _ t⟩

def tip (m : Machine 16) (s : Fin 16) (x : ℤ → Bool) : Word → Fin 16 × Bool
  | [] => (s,x 0)
  | a::w => tip m ((m s (x 0)).getD (false,false,s)).2.2 (shift x a.1 a.2) w

theorem enabled (m : Machine 16) (s : Fin 16) (x : ℤ → Bool) (w : Word)
    (h : plays m s x w) (q : Fin 16) (b : Bool) (no : ¬Uses m q b s x w)
    (ne : tip m s x w ≠ (q,b)) :
    ∃ a, plays (remove (fill m) q b) s x (w++[a]) := by
  induction w generalizing s x with
  | nil =>
    rw [tip,Ne,Prod.mk.injEq] at ne
    obtain ⟨⟨c,d⟩,t⟩ := continueFilled m s x [] h
    obtain ⟨u,e,_⟩ := t
    exact ⟨(c,d),u,by rw [remove,ite_eq_right ne];exact e,True.intro⟩
  | cons a w ih =>
    obtain ⟨u,e,p⟩ := h
    rw [Uses] at no
    have first : ¬(s=q ∧ x 0=b) := fun bad => no (.inl bad)
    have later := fun t => no (.inr ⟨u,e,t⟩)
    simp only [tip,e,Option.getD_some] at ne
    obtain ⟨c,t⟩ := ih _ _ p later ne
    exact ⟨c,u,by rw [remove,ite_eq_right first];exact filledStep e,t⟩

theorem visits31 (m : Machine 16) (s : Fin 16) (x : ℤ → Bool)
    (go : plays m s x prefix200) (q : Fin 16) (b : Bool)
    (ne : tip m s x prefix200 ≠ (q,b)) : Uses m q b s x prefix200 := by
  by_contra no
  obtain ⟨a,h⟩ := enabled m _ _ _ go _ _ no ne
  exact forced16 _ ⟨q,b,by simp [remove]⟩ a ⟨s,x,h⟩

theorem usedIsDefined {m : Machine 16} {s q : Fin 16} {b : Bool} {x : ℤ → Bool} {w : Word}
    (h : plays m s x w) (u : Uses m q b s x w) : m q b ≠ none := by
  induction w generalizing s x with
  | nil => contradiction
  | cons a w ih =>
    obtain ⟨r,e,g⟩ := h
    rcases u with ⟨rfl,rfl⟩|⟨t,f,y⟩
    · rw [e];simp
    · rw [e,Option.some.injEq,Prod.mk.injEq,Prod.mk.injEq] at f
      rw [←f.2.2] at y
      exact ih g y

theorem uniqueHole (m : Machine 16) (s : Fin 16) (x : ℤ → Bool)
    (go : plays m s x prefix200) (h : hole m) (q : Fin 16) (b : Bool) :
    (m q b=none ↔ tip m s x prefix200=(q,b)) ∧
    (Uses m q b s x prefix200 ↔ m q b≠none) := by
  have each : ∀ p c, m p c=none → tip m s x prefix200=(p,c) := by
    intro p c e
    by_contra ne
    exact usedIsDefined go (visits31 _ _ _ go _ _ ne) e
  have both : m q b=none ↔ tip m s x prefix200=(q,b) := by
    refine ⟨each q b,?_⟩
    obtain ⟨p,c,e⟩ := h
    rw [each _ _ e,Prod.mk.injEq]
    rintro ⟨rfl,rfl⟩;exact e
  exact ⟨both,usedIsDefined go,fun f => visits31 _ _ _ go _ _ (mt both.mpr f)⟩

end Cut104
#print axioms Cut104.needs16
#print axioms Cut104.uniqueHole
