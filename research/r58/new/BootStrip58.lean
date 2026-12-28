import SeedWalk55
/-! Horizontal paths that only read and preserve ones. They need not
be monotone. The endpoint is allowed to be outside the strip. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Goldbach18.Strip58
open Seed55 Twin33 Cross48
variable {k : ℕ}

inductive Line (M : Machine k) (l h : ℤ) : Fin k → ℤ → Fin k → ℤ → Prop where
  | refl (a : Fin k) (i : ℤ) : Line M l h a i a i
  | next {a b c : Fin k} {i j t : ℤ} {d : Bool}
      (left : l ≤ i) (right : i ≤ h) (act1 : act M a true = some (true,d,b))
      (atNext : j=i+dir d) (rest : Line M l h b j c t) : Line M l h a i c t

variable {M : Machine k} {a b c : Fin k} {l h i j u v t : ℤ}
namespace Line

theorem join (p : Line M l h a i b j) (q : Line M l h b j c t) : Line M l h a i c t := by
  induction p with
  | refl => exact q
  | next g h x y _ ih => exact .next g h x y (ih q)

theorem shift (p : Line M l h a i b j) (x : ℤ) (lo : 0 ≤ x) (hi : x ≤ t) :
    Line M l (h+t) a (i+x) b (j+x) := by
  induction p with
  | refl => exact .refl _ _
  | next g h y z _ ih => exact .next (by omega) (by omega) y (by omega) ih

lemma widen (p : Line M l h a i b j) (hi : 0 ≤ t) :
    Line M l (h+t) a i b j := by simpa using p.shift 0 le_rfl hi

theorem cut (p : Line M l h a i b j) (s : i ≤ u ∧ u ≤ j ∨ j ≤ u ∧ u ≤ i) :
    ∃ e, Line M l h a i e u ∧ Line M l h e u b j := by
  induction p with
  | refl a i =>
    rw [show u=i by omega]
    exact ⟨a,.refl _ _,.refl _ _⟩
  | @next a b c i j k d x y z g p ih =>
    by_cases r : u=i
    · subst u
      exact ⟨a,.refl _ _,.next x y z g p⟩
    have one : j=i+1 ∨ j=i-1 := by cases d <;> simp [dir] at g <;> omega
    obtain ⟨e,e1,e2⟩ := ih (by omega)
    exact ⟨e,.next x y z g e1,e2⟩

/-- Keep the states at ordered visits to the specified positions.
The path may revisit a position between two selected visits. -/
lemma sample (p : Line M l h a i b j) (slot : ℕ → ℤ) (zero : slot 0=i)
    (n : ℕ) (dirn : ∀ r, r < n →
      slot r ≤ slot (r+1) ∧ slot (r+1) ≤ j ∨ j ≤ slot (r+1) ∧ slot (r+1) ≤ slot r) :
    ∃ f : ℕ → Fin k, f 0=a ∧
      (∀ r s, r ≤ s → s ≤ n → Line M l h (f r) (slot r) (f s) (slot s)) ∧
      Line M l h (f n) (slot n) b j := by
  induction n with
  | zero =>
    refine ⟨fun _ => a,rfl,?_,by rwa [zero]⟩
    intro r s x y
    rw [show r=s by omega]
    exact .refl _ _
  | succ n ih =>
    obtain ⟨f,q,prev,r⟩ := ih (fun i e => dirn i (by omega))
    obtain ⟨e,v,w⟩ := r.cut (dirn n (by omega))
    let g (i : ℕ) := if i=n+1 then e else f i
    have old (i : ℕ) (h : i ≤ n) : g i=f i := ite_eq_right (by omega)
    have last : g (n+1)=e := ite_eq_left rfl
    refine ⟨g,(old 0 (by omega)).trans q,?_,by rwa [last]⟩
    intro i j u t
    rcases eq_or_lt_of_le u with a|a
    · subst j
      exact .refl _ _
    rw [old i (by omega)]
    rcases eq_or_lt_of_le t with rfl|s
    · rw [last]
      exact (prev _ n (by omega) le_rfl).join v
    rw [old j (by omega)]
    exact prev _ _ u (by omega)

theorem repeatR (p : Line M l h a i a j) {d : ℕ} (e : j=i+d) (m : ℕ) :
    Line M l (h+↑(d*m)) a i a (j+↑(d*m)) := by
  induction m with
  | zero => simpa using p
  | succ m ih =>
    have x := p.shift (↑(d*(m+1))) (by omega) le_rfl
    have y := ih.widen (show (0:ℤ) ≤ d by omega)
    push_cast at x y ⊢
    rw [mul_add,mul_one] at x ⊢
    rw [show i+(d*m+d:ℤ)=j+d*m by omega] at x
    rw [add_assoc h] at y
    exact y.join x

theorem repeatL (p : Line M l h a i a j) {d : ℕ} (e : i=j+d) (m : ℕ) :
    Line M l (h+↑(d*m)) a (i+↑(d*m)) a j := by
  induction m with
  | zero => simpa using p
  | succ m ih =>
    have x := p.shift (↑(d*(m+1))) (by omega) le_rfl
    have y := ih.widen (show (0:ℤ) ≤ d by omega)
    push_cast at x y ⊢
    rw [mul_add,mul_one] at x ⊢
    rw [show j+(d*m+d:ℤ)=i+d*m by omega] at x
    rw [add_assoc h] at y
    exact x.join y

/-- Only the part inside the strip is repeated. -/
theorem liftR (p : Line M l h a i b j) (wide : i+k ≤ j) {D : ℕ}
    (many : ∀ d : ℕ, 0 < d → d ≤ k → d ∣ D) :
    Line M l (h+D) a i b (j+D) := by
  obtain ⟨f,z,g,w⟩ := p.sample (fun r => i+r) (by simp) k
    (fun r t => .inl ⟨by simp,by omega⟩)
  obtain ⟨s,t,n,x⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun s : Fin (k+1) => f s.val) (by simp)
  obtain ⟨r,s,lt,le,e⟩ : ∃ r s : ℕ, r < s ∧ s ≤ k ∧ f r=f s := by
    rcases lt_or_gt_of_ne n with u|u
    · exact ⟨_,_,u,Nat.lt_succ_iff.mp t.isLt,x⟩
    exact ⟨_,_,u,Nat.lt_succ_iff.mp s.isLt,x.symm⟩
  have pre := g 0 r (by omega) (by omega)
  have mid := g r s lt.le le
  have post := (g s k le le_rfl).join w
  rw [z,Nat.cast_zero,add_zero] at pre
  rw [e] at mid pre
  obtain ⟨m,rfl⟩ := many (s-r) (by omega) (by omega)
  have y := mid.repeatR (d:=s-r) (by omega) m
  exact ((pre.widen (by omega)).join y).join (post.shift _ (by omega) le_rfl)

theorem liftL (p : Line M l h a i b j) (wide : j+k ≤ i) {D : ℕ}
    (many : ∀ d : ℕ, 0 < d → d ≤ k → d ∣ D) :
    Line M l (h+D) a (i+D) b j := by
  obtain ⟨f,z,g,w⟩ := p.sample (fun r => i-r) (by simp) k
    (fun r t => .inr ⟨by omega,by omega⟩)
  obtain ⟨s,t,n,x⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun s : Fin (k+1) => f s.val) (by simp)
  obtain ⟨r,s,lt,le,e⟩ : ∃ r s : ℕ, r < s ∧ s ≤ k ∧ f r=f s := by
    rcases lt_or_gt_of_ne n with u|u
    · exact ⟨_,_,u,Nat.lt_succ_iff.mp t.isLt,x⟩
    exact ⟨_,_,u,Nat.lt_succ_iff.mp s.isLt,x.symm⟩
  have pre := g 0 r (by omega) (by omega)
  have mid := g r s lt.le le
  have post := (g s k le le_rfl).join w
  rw [z,Nat.cast_zero,sub_zero] at pre
  rw [e] at mid pre
  obtain ⟨m,rfl⟩ := many (s-r) (by omega) (by omega)
  have y := mid.repeatL (d:=s-r) (by omega) m
  exact ((pre.shift _ (by omega) le_rfl).join y).join (post.widen (by omega))

end Line
end Goldbach18.Strip58
#print axioms Goldbach18.Strip58.Line.liftR
#print axioms Goldbach18.Strip58.Line.liftL
