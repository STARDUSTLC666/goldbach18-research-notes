import FlowCover62
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
namespace New18.Room.Flow62
open Head Rotor34 Flow41 Orbit31 Control Contact36 Flow58 Flow59 Flow60
variable {i j k t u a b n m s p q : ℕ} {c d : ℤ}


/-- Both endpoints of each step have opposite coordinate parities. -/
theorem parity (t : ℕ) : pos t % 2=(t:ℤ)%2 := by
  induction t with
  | zero => rfl
  | succ t ih => have := turn t;omega

lemma prev (h : Rise c (t+1)) : Flow41.square t c=false := by
  have a := (rises h).1
  have b := turn t
  exact (Blink46.stays (t:=t) (show pos t≠c by omega)).symm.trans h.1

def Half (c : ℤ) (t : ℕ) :=
  Flow41.square t c=false ∧ Flow41.square (t+2) c=true ∧
  Flow41.square (t+6) c=false ∧ Flow41.square (t+62) c=true

theorem half : Half c t ↔ Trigger c t ∨ Trigger c (t+1) := by
  constructor
  · rintro ⟨z,m,o,s⟩
    obtain ⟨n,a,b,u⟩ := first_rise z m
    rcases show n=t ∨ n=t+1 by omega with rfl|rfl
    · left
      have v : pos (n+61)≠c := by
        have := parity n
        have := parity (n+61)
        have := (rises u).1
        omega
      exact ⟨u,(odd_after u).symm.trans o,(Blink46.stays v).symm.trans s⟩
    exact .inr ⟨u,o,s⟩
  rintro (v|v)
  · obtain ⟨z,h,f,e⟩ := word.mp v
    have b : Rise c (t+60) := ⟨f _ (by omega) le_rfl,e⟩
    exact ⟨z,h _ (by omega) (by omega),f _ (by omega) (by omega),
      hold_four b _ (by omega) (by omega)⟩
  exact ⟨prev v.1,v.1.2,v.2.1,v.2.2⟩

def Subword (f : ℕ → Bool) (n : ℕ) :=
    f n=false ∧ (∀ i, 1 ≤ i → i≤30 → f (n+i)=decide (i≤2)) ∧ f (n+31)=true

def along (c : ℤ) (u i : ℕ) := Flow41.square (u+2*i) c

theorem sampled : Subword (along c u) n ↔ Half c (u+2*n) := by
  unfold Subword along
  constructor
  · rintro ⟨z,g,e⟩
    refine ⟨z,?_,?_,?_⟩
    · rw [show u+2*n+2=u+2*(n+1) by omega]
      exact g _ (by decide : 1≤1) (by decide)
    · rw [show u+2*n+6=u+2*(n+3) by omega]
      exact g _ (by decide : 1≤3) (by decide)
    rwa [show u+2*n+62=u+2*(n+31) by omega]
  intro w
  have a := w.1
  have s := w.2.2.2
  refine ⟨a,?_,by rwa [show u+2*(n+31)=u+2*n+62 by omega]⟩
  intro i l r
  obtain ⟨v,x⟩ : ∃ v, u+2*n ≤ v ∧ v ≤ u+2*n+1 ∧ Trigger c v := by
    rcases half.mp w with y|y
    · exact ⟨_,le_rfl,by omega,y⟩
    exact ⟨_,by omega,le_rfl,y⟩
  obtain ⟨h,j,y⟩ := x
  obtain ⟨_,m,b,_⟩ := word.mp y
  by_cases g : i≤2
  · rw [decide_eq_true g]
    exact m _ (by omega) (by omega)
  rw [decide_eq_false g]
  exact b _ (by omega) (by omega)

theorem future (c : ℤ) (u : ℕ) :
    (∃ n, Subword (along c u) n) ↔ ∃ t, u≤t ∧ Trigger c t := by
  constructor
  · rintro ⟨n,g⟩
    rcases half.mp (sampled.mp g) with y|y
    · exact ⟨_,by omega,y⟩
    exact ⟨_,by omega,y⟩
  rintro ⟨t,h,g⟩
  refine ⟨(t-u)/2,sampled.mpr (half.mpr ?_)⟩
  have a : t=u+2*((t-u)/2) ∨ t=u+2*((t-u)/2)+1 := by omega
  rcases a with a|a
  · exact .inl (by rwa [←a])
  exact .inr (by rwa [←a])

theorem once (x : Subword (along c u) n) (y : Subword (along d u) m) :
    c=d ∧ n=m := by
  rcases half.mp (sampled.mp x) with a|a <;>
    rcases half.mp (sampled.mp y) with b|b <;>
    have g := at_most_one a b <;> omega

end New18.Room.Flow62
#print axioms New18.Room.Flow62.half
#print axioms New18.Room.Flow62.sampled
#print axioms New18.Room.Flow62.future
#print axioms New18.Room.Flow62.once
