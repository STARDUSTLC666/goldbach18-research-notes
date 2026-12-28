import Tape68
/-! A deterministic scan. The entry may skip any prefix already known to fail. -/
set_option autoImplicit false
namespace TM17.Rows

variable {k : ℕ} {M : Machine k} {x y z : Config k} {t : ℕ}

def Halt (M : Machine k) (x : Config k) : Prop :=
  ∃ t y, run M x t = some y ∧ step M y = none

theorem stopped (h : run M x t = none) : Halt M x := by
  induction t with
  | zero => contradiction
  | succ t ih =>
    change (run M x t).bind (step M) = none at h
    cases a : run M x t with
    | none => exact ih a
    | some y =>
      rw [a] at h
      exact ⟨t, y, a, h⟩

theorem back (h : reaches M x y) (d : Halt M y) : Halt M x := by
  obtain ⟨i, _, e⟩ := h
  obtain ⟨j, z, a, b⟩ := d
  refine ⟨i+j,z,?_,b⟩
  rw [run_add, e]
  exact a

theorem shortens (h : reaches M x y) (atStop : run M x t = some z) (stop : step M z = none) :
    ∃ j < t, run M y j = some z := by
  obtain ⟨i, pos, a⟩ := h
  have le : i ≤ t := by
    by_contra! large
    rw [show i = t + (1 + (i-t-1)) by omega, run_add, atStop] at a
    change run M z (1+(i-t-1)) = some y at a
    rw [run_add] at a
    change (step M z).bind (fun u => run M u (i-t-1)) = some y at a
    rw [stop] at a
    contradiction
  rw [← Nat.add_sub_of_le le, run_add, a] at atStop
  exact ⟨t-i, by omega, atStop⟩

def Has (s : ℕ) : Prop := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=s
def Failure : Prop := ∃ s : ℕ, 4≤s ∧ s%2=0 ∧ ¬Has s
def EarlierClear (s q : ℕ) : Prop := ∀ a b : ℕ, a.Prime → b.Prime → a+b=s → q≤b
def First (p q : ℕ) : Prop := p.Prime ∧ q.Prime ∧ EarlierClear (p+q) q
def Row (C : ℕ → ℕ → Config k) (s : ℕ) (x : Config k) : Prop :=
  ∃ p q, 1≤p ∧ 2≤q ∧ p+q=s ∧ EarlierClear s q ∧ x=C p q

structure Scan (M : Machine k) (C W : ℕ → ℕ → Config k) : Prop where
  boundary : ∀ q, 2≤q → Halt M (C 1 q)
  reject : ∀ p q : ℕ, 2≤p → 2≤q → ¬(p.Prime ∧ q.Prime) → reaches M (C p q) (C (p-1) (q+1))
  accept : ∀ p q : ℕ, p.Prime → q.Prime → reaches M (C p q) (W p q)

variable {C W : ℕ → ℕ → Config k} {s p q a b : ℕ}

theorem First.ordered (h : First p q) : q≤p := h.2.2 q p h.2.1 h.1 (Nat.add_comm q p)
theorem First.same (h : First p q) (g : First a b) (e : p+q=a+b) : p=a ∧ q=b := by
  have := h.2.2 a b g.1 g.2.1 e.symm
  have := g.2.2 p q h.1 h.2.1 e
  omega

theorem beginTwo (C : ℕ → ℕ → Config k) (s : ℕ) (l : 4≤s) : Row C s (C (s-2) 2) :=
  ⟨s-2,2,by omega,by decide,by omega,fun _ _ _ hb _ => hb.two_le,rfl⟩

theorem beginThree (C : ℕ → ℕ → Config k) (s : ℕ) (l : 6≤s) (ev : s%2=0) :
    Row C s (C (s-3) 3) := by
  refine ⟨s-3,3,by omega,by decide,by omega,?_,rfl⟩
  intro a b pa pb e
  have := pb.two_le
  by_contra! small
  have div : 2 ∣ a := Nat.dvd_of_mod_eq_zero (by omega)
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two pa).mp div
  omega

theorem advanceClear (h : EarlierClear s q) (eq : p+q=s) (bad : ¬(p.Prime ∧ q.Prime)) :
    EarlierClear s (q+1) := by
  intro a b pa pb e
  have := h a b pa pb e
  by_contra! small
  exact bad ⟨by rwa [show p=a by omega], by rwa [show q=b by omega]⟩

/-- A full sum is searched by induction on the remaining left argument. -/
theorem scan (h : Scan M C W) (start : Row C s x) :
    (¬Has s ∧ Halt M x) ∨ ∃ a b, First a b ∧ a+b=s ∧ reaches M x (W a b) := by
  obtain ⟨p,q,hp,hq,eq,clear,rfl⟩ := start
  induction p using Nat.strong_induction_on generalizing q with
  | ind p ih =>
    by_cases high : 2≤p
    · by_cases good : p.Prime ∧ q.Prime
      · exact Or.inr ⟨p,q,⟨good.1,good.2,by rwa [eq]⟩,eq,h.accept p q good.1 good.2⟩
      have next := h.reject p q high hq good
      rcases ih (p-1) (by omega) (q+1) (by omega) (by omega) (by omega)
          (advanceClear clear eq good) with d | ⟨a,b,g,e,u⟩
      · exact Or.inl ⟨d.1,back next d.2⟩
      · exact Or.inr ⟨a,b,g,e,next.trans u⟩
    · have one : p=1 := by omega
      subst p
      refine Or.inl ⟨?_,h.boundary q hq⟩
      rintro ⟨a,b,pa,pb,e⟩
      have := clear a b pa pb e
      have := pa.two_le
      omega

end TM17.Rows
#print axioms TM17.Rows.scan
#print axioms TM17.Rows.beginThree
