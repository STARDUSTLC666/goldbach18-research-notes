import Ceiling56
/-! An optimal final output length in the restricted seven-control class. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Goldbach18.Port56
variable {f : Plug} {P : ℕ → Prop}
theorem Test.find (h : Test f P) (p q a : ℕ) (hp : 2≤p) (hq : 2≤q)
    (lo : 2≤a) (hi : a≤p) (x : P a) (y : P (p+q-a)) :
    grows f p q := by
  by_cases u : P p ∧ P q
  · exact (h.updates p q hp hq).1 u
  have lt : a<p := by
    by_contra! z
    rw [show a=p by omega,show p+q-p=q by omega] at y
    exact u ⟨(show p=a by omega).symm ▸ x,y⟩
  have eq : p-1+(q+1)=p+q := by omega
  have r := find h (p-1) (q+1) a (by omega) (by omega) lo (by omega) x (by rwa [eq])
  unfold grows at r
  rw [eq] at r
  exact ((h.updates p q hp hq).2 u).trans r
termination_by p

lemma safeSeven : Safe finiteRows := fun _ h n =>
  every_ordinary le_rfl h (fun e => n e.2)

theorem terminal : reaches finite (blank 5) (output 17 16) := by
  have w (p a : ℕ) (lo : 2≤a) (hi : a≤p)
      (yes : a=2 ∨ a=3 ∨ a=5 ∨ a=7)
      (also : p+2-a=2 ∨ p+2-a=3 ∨ p+2-a=5 ∨ p+2-a=7) :
      reaches finite (pair 14 p 2) (pair 14 (p+2) 2) := by
    exact seven.test.find p 2 a (by omega) le_rfl lo hi ((small a lo).mpr yes)
      ((small _ (by omega)).mpr also)
  have x : reaches finite (blank 5) (pair 14 2 2) := ⟨32,by decide,launch⟩
  have a := x.trans (w 2 2 (by decide) (by decide) (by decide) (by decide))
  have b := a.trans (w 4 3 (by decide) (by decide) (by decide) (by decide))
  have c := b.trans (w 6 3 (by decide) (by decide) (by decide) (by decide))
  have d := c.trans (w 8 5 (by decide) (by decide) (by decide) (by decide))
  have e := d.trans (w 10 5 (by decide) (by decide) (by decide) (by decide))
  have g := e.trans (w 12 7 (by decide) (by decide) (by decide) (by decide))
  exact g.trans (seven.large safeSeven ((small 2 le_rfl).mpr (.inl rfl))
    14 2 (by decide) le_rfl (by decide))

lemma final_eq {m n : ℕ} (x : reaches (board f) (blank 5) (output 17 m))
    (y : reaches (board f) (blank 5) (output 17 n)) : m=n := by
  obtain ⟨t,_,a⟩ := x
  obtain ⟨u,_,b⟩ := y
  obtain ⟨p,r,g⟩ := Cross49.after (halt f _) a b
  obtain ⟨q,s,_⟩ := Cross49.after (halt f _) b a
  have : p=0 := by omega
  subst p
  exact Unit51.length_eq (Option.some.inj g).symm

def FinalLength (n : ℕ) : Prop :=
  ∃ (f : Plug) (k : ℕ), k≤7 ∧ Nonempty (Reader f k) ∧ Safe f ∧
    reaches (board f) (blank 5) (pair 14 2 2) ∧ reaches (board f) (blank 5) (output 17 n)

theorem longest : IsGreatest {n | FinalLength n} 16 := by
  constructor
  · exact ⟨finiteRows,7,le_rfl,⟨seven⟩,safeSeven,⟨32,by decide,launch⟩,terminal⟩
  rintro n ⟨f,k,u,⟨d⟩,s,b,g⟩
  obtain ⟨m,z,h⟩ := d.ceiling s b
  have := final_eq g h
  change n≤16
  omega

end Goldbach18.Port56
#print axioms Goldbach18.Port56.terminal
#print axioms Goldbach18.Port56.longest
