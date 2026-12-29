import CrossSignal
/-! With a malformed right input of two, the bounded trial is
forced to use divisor one. The resulting growing orbit never visits
a legitimate even search point. -/
set_option autoImplicit false
set_option maxHeartbeats 2700000
namespace TM17.Next.Cross
variable {x y z : X} {t n m p : ℕ}

def alternate (n : ℕ) := view (R (k:=17) 1 [false,true,false,false] (false::one n [false,false]))

theorem finalStates (n t : ℕ) :
    run machine (out n) t=some (out n) ∨ run machine (out n) t=some (alternate n) := by
  induction t with
  | zero => exact Or.inl rfl
  | succ t ih =>
    rw [run_add]
    rcases ih with h|h
    · rw [h];exact Or.inr (iterate_sound
        (show Go machine 1 (endFrame n [])
          (R 1 [false,true,false,false] (false::one n [false,false])) from rfl))
    rw [h]
    exact Or.inl (iterate_sound (show Go machine 1
      (R 1 [false,true,false,false] (false::one n [false,false]))
      (endFrame n []) from rfl))

theorem widthEq (h : out n=out m) : n=m := by
  have imp (i j : ℕ) (lt : i<j) (e : out i=out j) : False := by
    have q := congrArg (fun z : X => z.2 (.ofNat (i+2))) e
    change (one i [false,false])[i]?.getD false=(one j [false,false])[i]?.getD false at q
    have a : (one i [false,false])[i]?.getD false=true := by
      rw [q]
      exact (read_rep _ _ _ _).mpr (Or.inl ⟨lt,rfl⟩)
    simp [one,read_rep] at a
  rcases lt_trichotomy n m with l|e|r
  · exact (imp _ _ l h).elim
  · exact e
  exact (imp _ _ r h.symm).elim

theorem oddEnd (odd : ¬2∣n) : ¬Live (out n) := by
  intro live
  obtain ⟨t,_,y,h,sig⟩ := live 0
  rcases finalStates n t with f|f
  · rw [f] at h
    obtain rfl := Option.some.inj h
    rcases sig with s|⟨m,_,e,q⟩
    · exact absurd (show (12:Fin 17)=3 from s.1) (by decide)
    exact odd ((widthEq q).symm ▸ e)
  rw [f] at h
  obtain rfl := Option.some.inj h
  rcases sig with s|⟨m,_,_,q⟩
  · exact absurd (show (1:Fin 17)=3 from s.1) (by decide)
  exact absurd (show (1:Fin 17)=12 from congrArg Prod.fst q) (by decide)

def cut : Machine 17 := fun s => if s=3 then ((machine s).1,none) else machine s

theorem rulesCut : ColorCore.Rules code labels cut := by constructor <;> rfl

theorem projectStep (f : step cut x=some y) : step machine x=some y := by
  by_cases e : x.1=3
  · simp only [step,cut,ite_eq_left e] at f
    by_cases b : x.2 0=true
    · simp [b] at f
    simp only [step,e,b]
    simp only [b,e] at f
    exact f
  simp only [step,cut,ite_eq_right e] at f
  exact f

theorem project (f : run cut x t=some y) : run machine x t=some y := by
  induction t generalizing y with
  | zero => exact f
  | succ t ih =>
    change (run cut x t).bind _=some y at f
    obtain ⟨z,h,g⟩ := Option.bind_eq_some_iff.mp f
    rw [run_add,ih h]
    exact projectStep g

def narrow (p : ℕ) (r : Bits) := gate p 0 [false] (word r)

theorem narrowPad (p : ℕ) :
    view (narrow p (more []))=view (narrow p []) := by
  refine Prod.ext rfl ?_
  funext i
  cases i with
  | negSucc j => rfl
  | ofNat j =>
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
    | j+8 => rfl

theorem cutCancel {b x z : Tape 17} (first : Go cut 1 b x) (pos : 0<t)
    (g : Go cut t b z) : Go cut (t-1) x z := by
  have h (u : ℕ) : iterate cut b (1+u)=iterate cut x u := by
    induction u with
    | zero => exact first
    | succ u ih =>
      change (iterate cut b (1+u)).bind _=(iterate cut x u).bind _
      rw [ih]
  unfold Go
  rw [←h,show 1+(t-1)=t by omega]
  exact g

theorem narrowStep (p : ℕ) :
    ∃ t, 0<t ∧ run cut (view (narrow p [])) t=some (view (narrow (p+2) [])) := by
  have h : Go cut 21 (narrow p (more [])) (post (joined p 2 [] [])) := rfl
  obtain ⟨a,⟨_,bd,_⟩,g⟩ := ColorCore.bounded rulesCut 0 p (p+2) (by omega) [false] (word [])
  have eq : a=0 := by omega
  rw [eq] at g
  have latter : Go cut (Split.trialCost 0 p-1) (post (joined p 2 [] [])) (narrow (p+2) []) :=
    cutCancel (show Go cut 1 (joined p 2 [] []) (post (joined p 2 [] [])) from rfl)
      (by rw [Split.trialCost];omega) g
  rw [←narrowPad p]
  exact ⟨_,by omega,iterate_sound (h.plus latter)⟩

theorem grows (p i : ℕ) :
    ∃ t, i≤t ∧ run cut (view (narrow p [])) t=some (view (narrow (p+2*i) [])) := by
  induction i with
  | zero => exact ⟨0,le_rfl,rfl⟩
  | succ i ih =>
    obtain ⟨u,a,g⟩ := ih
    obtain ⟨v,b,h⟩ := narrowStep (p+2*i)
    refine ⟨u+v,by omega,?_⟩
    rw [run_add,g,show p+2*(i+1)=p+2*i+2 by omega]
    exact h

theorem narrowDead (p : ℕ) : ¬Live (view (narrow p [])) := by
  intro live
  obtain ⟨i,_,y,h,sig⟩ := live 0
  obtain ⟨t,le,g⟩ := grows p (i+1)
  obtain ⟨b,rfl⟩ : ∃ b,t=i+(1+b) := ⟨t-i-1,by omega⟩
  rcases sig with d|⟨n,_,_,rfl⟩
  · rw [run_add] at g
    obtain ⟨z,u,v⟩ := Option.bind_eq_some_iff.mp g
    have e := project u
    rw [h] at e
    obtain rfl := Option.some.inj e
    rw [run_add] at v
    have k : step cut y=none := by simp [step,cut,d.1,d.2]
    change (step cut y).bind _=some _ at v
    rw [k] at v;contradiction
  have e := project g
  rw [run_add,h,Option.bind_some] at e
  rcases finalStates n (1+b) with k|k
  · rw [k] at e
    exact absurd (show (12:Fin 17)=3 from congrArg Prod.fst (Option.some.inj e)) (by decide)
  rw [k] at e
  exact absurd (show (1:Fin 17)=3 from congrArg Prod.fst (Option.some.inj e)) (by decide)

theorem rightTwo (hp : p.Prime) : ¬Live (view (point p 2 [] [])) := by
  have h := left hp.two_le 2 [false] []
  rw [(test hp.two_le [] []).1.zero.mpr hp] at h
  have pos : 0<Split.testTime p := by
    unfold Split.testTime
    cases p-2 <;> simp only [Split.trialCost,Split.passCost] <;> omega
  exact fun l => narrowDead p ((shift (go (cancel (first _ _ _ _) pos h))).mp l)

end TM17.Next.Cross
#print axioms TM17.Next.Cross.rightTwo
#print axioms TM17.Next.Cross.grows
#print axioms TM17.Next.Cross.oddEnd
