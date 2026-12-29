import PocketSharp
import PocketWing
/-! A sharp time bound, even when the preparatory machine can be arbitrary.
The change of table after startup is external. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace TM17.Next.Pocket
open Cross

def Frame {k : ℕ} (x : Config k) (a b : ℕ) : Prop :=
  ∀ i : ℤ, x.2 i=true → -(a:ℤ)≤i ∧ i≤b ∧ (i=0 → 0<a ∧ 0<b)

theorem bounds {k : ℕ} {M : Machine k} {s : Fin k} {t : ℕ} {x : Config k}
    (h : run M (blank s) t=some x) : ∃ a b, a+b=t ∧ Frame x a b := by
  induction t generalizing x with
  | zero =>
    obtain rfl : blank s=x := Option.some.inj h
    exact ⟨0,0,rfl,fun _ e => absurd e (by change ¬false=true;decide)⟩
  | succ t ih =>
    change (run M (blank s) t).bind (step M)=some x at h
    obtain ⟨y,path,g⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a,b,eq,fr⟩ := ih path
    unfold step at g
    obtain ⟨⟨bit,r,q⟩,_,e⟩ := Option.map_eq_some_iff.mp g
    subst x
    cases r with
    | true =>
      refine ⟨a+1,b,by omega,?_⟩
      intro i v
      change (if i+1=0 then bit else y.2 (i+1))=true at v
      split at v
      · omega
      have z := fr _ v
      omega
    | false =>
      refine ⟨a,b+1,by omega,?_⟩
      intro i v
      change (if i+ -1=0 then bit else y.2 (i+ -1))=true at v
      split at v
      · omega
      have z := fr _ v
      omega

theorem outside {x : X} {a b : ℕ} (h : Frame x a b) (i : ℤ)
    (lo : i< -(a:ℤ) ∨ b<i ∨ (i=0 ∧ (a=0 ∨ b=0))) : x.2 i=false := by
  cases e : x.2 i with
  | false => rfl
  | true => have := h i e;omega

theorem leftWing {x : X} (h : Frame x 4 0) : ¬Enters x := by
  have e : view (wing x.1 false (x.2 (-1)) (x.2 (-2)) (x.2 (-3)) (x.2 (-4)))=x := by
    refine Prod.ext rfl ?_
    funext i
    cases i with
    | negSucc j =>
      match j with
      | 0 | 1 | 2 | 3 => rfl
      | j+4 =>
        rw [outside h (.negSucc (j+4)) (by omega)]
        exact allZero_zero 2 allZero_nil j
    | ofNat j =>
      rw [outside h (.ofNat j) (by rw [co];omega)]
      cases j with
      | zero => rfl
      | succ j => exact allZero_zero 6 allZero_nil j
  exact fun g => wingDead _ _ _ _ _ _ (e.symm ▸ g)

theorem rightWing {x : X} (h : Frame x 0 4) : ¬Enters x := by
  have e : view (wing x.1 true (x.2 1) (x.2 2) (x.2 3) (x.2 4))=x := by
    refine Prod.ext rfl ?_
    funext i
    cases i with
    | negSucc j =>
      rw [outside h (.negSucc j) (by omega)]
      exact allZero_zero 6 allZero_nil j
    | ofNat j =>
      match j with
      | 0 => exact (outside h (.ofNat 0) (by rw [co];omega)).symm
      | 1 | 2 | 3 | 4 => rfl
      | j+5 =>
        rw [outside h (.ofNat (j+5)) (by rw [co];omega)]
        exact allZero_zero 2 allZero_nil j
  exact fun g => wingDead _ _ _ _ _ _ (e.symm ▸ g)

theorem prefixLowerAny {k : ℕ} {M : Machine k} {s : Fin k} {t : ℕ}
    {y : Config k} {q : Fin 17}
    (h : run M (blank s) t=some y) (g : Enters (q,y.2)) : 5≤t := by
  by_contra! v
  let x : X := (q,y.2)
  obtain ⟨a,b,eq,p⟩ := bounds h
  have fr : Frame x a b := p
  by_cases u : a=4
  · rw [u,show b=0 by omega] at fr
    exact leftWing fr g
  by_cases w : b=4
  · rw [w,show a=0 by omega] at fr
    exact rightWing fr g
  have n := necessary x (fun i v => outside fr _ (by omega)) g
  have := fr _ n.1
  have := fr _ n.2.1
  omega

theorem prefixLower {M : Machine 17} {s : Fin 17} {t : ℕ} {x : X}
    (h : run M (blank s) t=some x) (g : Enters x) : 5≤t :=
  prefixLowerAny (q:=x.1) h g

def prefixTable : Machine 17
  | 0 => (some (true,true,1),none)
  | 1 => (some (true,true,2),none)
  | 2 => (some (false,true,4),none)
  | 4 => (some (true,true,5),none)
  | 5 => (some (false,true,3),none)
  | _ => (none,none)

def prepared : Tape 17 := ⟨3,[false,true,false,true,true],false,[]⟩

theorem ready : run prefixTable (blank 0) 5=some (view prepared) := by
  apply congrArg some
  refine Prod.ext rfl ?_
  funext i
  change (if i+1=0 then false else if i+1+1=0 then true else
    if i+1+1+1=0 then false else if i+1+1+1+1=0 then true else
    if i+1+1+1+1+1=0 then true else false) = _
  cases i with
  | negSucc j =>
    match j with
    | 0 | 1 | 2 | 3 | 4 => rfl
    | j+5 => rfl
  | ofNat j =>
    cases j <;> rfl

theorem prefixSharp : ∃ M : Machine 17, ∃ x,
    run M (blank 0) 5=some x ∧ run machine x 80=some (view (lane 6 [])) ∧ Enters x := by
  have r : run machine (view prepared) 80=some (view (lane 6 [])) :=
    exactPath (by decide +kernel)
  exact ⟨prefixTable,_,ready,r,3,3,by decide,by decide,by decide,80,r⟩

end TM17.Next.Pocket
#print axioms TM17.Next.Pocket.bounds
#print axioms TM17.Next.Pocket.prefixLowerAny
#print axioms TM17.Next.Pocket.prefixLower
#print axioms TM17.Next.Pocket.prefixSharp
