import HeadSlope
/-! One absolute bit per geometric sample. Adjacent bits at one common
time detect exact finite windows of possible first failures. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace New18.Head
open Tick (Prior bad_before)
variable {r k z n t : ℕ}

theorem hit_three (k : ℕ) : ∃ a : ℕ, Pattern k ((3^a:ℕ):ℤ) := by
  have t : ∃ a : ℕ, k+2<3^a := ⟨k+2,
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) _)⟩
  have h := Nat.find_spec t
  cases v : Nat.find t with
  | zero => rw [v,pow_zero] at h;omega
  | succ a =>
    have b := Nat.find_min t (show a<Nat.find t by omega)
    rw [v,pow_succ] at h
    refine ⟨a+1,?_⟩
    rw [pow_succ]
    unfold Pattern;omega

theorem single_bit :
    FullNoRepeat ↔ ∀ a : ℕ, ink (settle ((3^a:ℕ):ℤ)) ((3^a:ℕ):ℤ)=false := by
  rw [full_equivalence]
  refine ⟨fun g a => empty_end.mp g _,fun h => ?_⟩
  by_contra ng
  obtain ⟨m,f⟩ := exists_first_bad ng
  have := f.1
  have := f.2.1
  obtain ⟨k,rfl⟩ : ∃ k,m=2*k+4 := ⟨(m-4)/2,by omega⟩
  obtain ⟨a,z⟩ := hit_three k
  have v := (end_iff _).mpr ⟨k,f,z⟩
  rw [endBit,h] at v
  contradiction

/-- A geometric progression with integral ratio >3 misses arbitrarily
large possible shapes. No arithmetic failure is assumed or produced. -/
theorem misses {b : ℕ} (hb : 4≤b) (r : ℕ) :
    ∃ k≥r, ∀ a : ℕ, ¬Pattern k ((b^a:ℕ):ℤ) := by
  let u := r+2
  have z : r+2<b^u := Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_left (by omega : 2≤b) _)
  have p : 3*b^u < b^(u+1) := by
    rw [pow_succ,mul_comm]
    exact Nat.mul_lt_mul_of_pos_left (show 3<b by omega) (show 0<b^u by omega)
  refine ⟨b^u-2,by omega,?_⟩
  intro a
  unfold Pattern
  by_cases e : a≤u
  · have := Nat.pow_le_pow_right (show 0<b by omega) e
    by_cases eq : a=u
    · subst a
      intro h
      exact False.elim (by omega)
    have q := Nat.pow_le_pow_right (show 0<b by omega) (show a+1≤u by omega)
    rw [pow_succ] at q
    have v := Nat.mul_le_mul_left (b^a) hb
    omega
  have l := Nat.pow_le_pow_right (show 0<b by omega) (show u+1≤a by omega)
  omega

def pulse (r : ℕ) :=
  let z := 3*r+6
  let t := settle z
  ink t (z-1:ℤ)=true ∨ ink t z=true

lemma before_settle (l : (z:ℤ)≤(n:ℤ)) : settle z≤settle n := by
  unfold settle
  exact Nat.div_le_div_right (Nat.pow_le_pow_left (by omega) _)

theorem pulse_iff (r : ℕ) :
    pulse r ↔ ∃ k, r≤k ∧ k≤3*r+6 ∧ FirstBad (2*k+4) := by
  unfold pulse
  dsimp only
  rw [show ((3*r+6:ℕ):ℤ)-1=((3*r+5:ℕ):ℤ) by omega,
      after_settle (before_settle (by omega : ((3*r+5:ℕ):ℤ)≤((3*r+6:ℕ):ℤ))),
      after_settle le_rfl]
  unfold Pattern
  constructor
  · rintro (⟨k,f,h⟩|⟨k,f,h⟩) <;> exact ⟨k,by omega,by omega,f⟩
  rintro ⟨k,g,u,f⟩
  by_cases w : k=3*r+4
  · exact .inl ⟨k,f,by omega⟩
  exact .inr ⟨k,f,by omega⟩

theorem triple_range (h : Prior r) : Prior (3*r+7) ↔ ¬pulse r := by
  rw [pulse_iff]
  constructor
  · rintro p ⟨k,_,b,f⟩
    exact f.2.2.1 (p _ (by omega) f.1 f.2.1)
  intro g
  by_contra ng
  obtain ⟨k,b,f⟩ := bad_before ng
  have a : r≤k := by
    by_contra! n
    exact f.2.2.1 (h _ (by omega) f.1 f.2.1)
  exact g ⟨k,a,by omega,f⟩

/-- One predicate on the same pair of cells at geometrically increasing
locations suffices to propagate any finite verified base. -/
def seq (r : ℕ) : ℕ → ℕ
  | 0 => r
  | i+1 => 3*seq r i+7

theorem bootstrap (h : Prior r) :
    GB ↔ ∀ i, ¬pulse (seq r i) := by
  constructor
  · intro g i
    exact (triple_range (r:=seq r i) (fun n _ => g n)).mp (fun n _ => g n)
  intro b
  have w (i : ℕ) : i≤seq r i ∧ Prior (seq r i) := by
    induction i with
    | zero => exact ⟨Nat.zero_le _,h⟩
    | succ i ih => rw [seq];exact ⟨by omega,(triple_range ih.2).mpr (b i)⟩
  intro n e l
  obtain ⟨a,p⟩ := w n
  exact p _ (by omega) e l

theorem from_verified :
    FullNoRepeat ↔ ∀ i, ¬pulse (seq 90000000 i) := by
  rw [full_equivalence]
  exact bootstrap (fun _ l e u => finiteGB e u (by omega))
end New18.Head
#print axioms New18.Head.single_bit
#print axioms New18.Head.misses
#print axioms New18.Head.pulse_iff
#print axioms New18.Head.triple_range
#print axioms New18.Head.from_verified
