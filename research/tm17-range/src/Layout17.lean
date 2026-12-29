import Join17
/-! Physical tape layout and the small-input hazard of moving a separator
by a fixed distance without clipping the divisor at one. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace TM17.Next.Range
variable {n d p q : ℕ}

theorem layout (v : Legal n d) (l r : Bits) :
    input n d l r = R 1 (one d (false::one (n-d) (false::l))) (false::r) := by
  have := v.pos
  have := v.small
  rw [input,trial,show d-1+1=d by omega,show n-d-1+1=n-d by omega]

theorem readLeft (v : Legal n d) (l r : Bits) (i : ℕ) :
    (view (input n d l r)).2 (.negSucc i)=true ↔
      (i≤n ∧ i≠d) ∨ (n+2≤i ∧ l[i-(n+2)]?.getD false=true) := by
  rw [layout v]
  change (rep true d (rep false 1 (rep true (n-d) (rep false 1 l))))[i]?.getD false=true ↔ _
  have hi := v.small
  have hp := v.pos
  simp [read_rep,show i-d-1-(n-d)-1=i-(n+2) by omega]
  cases l[i-(n+2)]?.getD false <;> simp <;> omega

/-- The only edits on the two-way tape are at −(d+1) and −n. -/
theorem twoEdits (v : Legal n d) (l r : Bits) (i : ℤ) :
    (view (input n d l r)).2 i =
      if i=Int.negSucc d then false
      else if i=Int.negSucc (n-1) then true
      else (view (trial (n-2) 0 l r)).2 i := by
  rw [←full_input v.two]
  cases i with
  | ofNat j => cases j <;> rfl
  | negSucc j =>
    apply Bool.eq_iff_iff.mpr
    rw [readLeft v]
    have h := v.small
    have p := v.pos
    split_ifs <;> simp [readLeft (full v.two).toLegal] <;>
      cases l[j-(n+2)]?.getD false <;> simp <;> omega

/-- The d=0 layout has n consecutive ones followed by two zeros.
If B enters the second zero, the machine repeats after two steps. -/
def outer (n : ℕ) (l r : Bits) : Tape 17 :=
  R 1 (false::one n (false::l)) (false::r)

theorem twoCycle (n : ℕ) (l r : Bits) (t : ℕ) :
    run machine (view (outer n l r)) (2*t)=some (view (outer n l r)) ∧
    run machine (view (outer n l r)) (2*t+1)=
      some (view (L 12 (false::one n (false::l)) (false::r))) := by
  have g : Go machine (2*t) (outer n l r) (outer n l r) := by
    induction t with
    | zero => exact Go.refl _ _
    | succ t ih =>
      rw [Nat.mul_succ]
      exact ih.plus (show Go machine 2 (outer n l r) (outer n l r) from rfl)
  have a : Go machine 1 (outer n l r)
      (L 12 (false::one n (false::l)) (false::r)) := rfl
  exact ⟨iterate_sound g,iterate_sound (g.plus a)⟩

/-- Entry at the first zero instead. Set r=false::tail for a second zero. -/
def raw (n : ℕ) (l r : Bits) : Tape 17 := R 1 (one n (false::l)) (false::r)

def west (n : ℕ) (r : Bits) := true::zero (n-1) (true::false::r)

theorem enterRay (hn : 1≤n) (r : Bits) :
    Go machine (n+2) (raw n [false] r) (L 7 [] (west n r)) := by
  obtain ⟨k,rfl⟩ : ∃ k,n=k+1 := ⟨n-1,by omega⟩
  have start : Go machine 2 (raw (k+1) [false] r)
      (L 6 (one k [false,false]) (true::false::r)) := rfl
  have scan := Go.sweepL (show act machine 6 true=some (false,false,6) from rfl)
    k [false,false] (true::false::r)
  have last : Go machine 1 (L 6 [false,false] (zero k (true::false::r)))
      (L 7 [] (west (k+1) r)) := rfl
  exact ((start.plus scan).plus last).time (by omega)

/-- Reaching the far boundary in an unguarded left trial produces a
one-directional sweep forever. Every continuation is defined. -/
theorem ray (hn : 1≤n) (r : Bits) (t : ℕ) :
    run machine (view (raw n [false] r)) (n+2+t)=
      some (view (L 7 [] (zero t (west n r)))) := by
  have g : Go machine t (L 7 [] (west n r)) (L 7 [] (zero t (west n r))) := by
    induction t with
    | zero => exact Go.refl _ _
    | succ t ih =>
      have step : Go machine 1 (L 7 [] (zero t (west n r)))
          (L 7 [] (zero (t+1) (west n r))) := rfl
      exact ih.plus step
  exact iterate_sound ((enterRay hn r).plus g)

/-- On the right the same missing zero joins the two input blocks and
tests p+q+1 from divisor q. -/
theorem overlap (p : ℕ) (hq : 1≤q) (l r : Bits) :
    raw q (one (p+1) (false::l)) r = input (p+q+1) q l r := by
  rw [layout (show Legal (p+q+1) q from ⟨hq,by omega⟩),show p+q+1-q=p+1 by omega]
  rfl

theorem falseReject (l r : Bits) :
    Nat.Prime 5 ∧ Nat.Prime 3 ∧
    Go machine (time 9 3) (raw 3 (one (5+1) (false::l)) r) (gate 9 2 l r) := by
  have v : Legal 9 3 := ⟨by decide,by decide⟩
  obtain ⟨a,h,g⟩ := verify v
  have correct : Hit 9 3 2 := ⟨by decide,by decide,by intros;omega⟩
  rw [h.unique correct] at g
  refine ⟨by decide +kernel,by decide +kernel,?_⟩
  rw [overlap 5 (by decide)]
  exact g l r

end TM17.Next.Range
#print axioms TM17.Next.Range.twoEdits
#print axioms TM17.Next.Range.twoCycle
#print axioms TM17.Next.Range.ray
#print axioms TM17.Next.Range.overlap
#print axioms TM17.Next.Range.falseReject
