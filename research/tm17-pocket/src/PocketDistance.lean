import PocketPrefix
/-! If both ends of the seven-cell window are needed, the head must
also walk back from one end. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace TM17.Next.Pocket
open Cross

theorem distance {k : ℕ} {M : Machine k} {s : Fin k} {t : ℕ} {x : Config k}
    (h : run M (blank s) t=some x) (i j : ℤ)
    (u : x.2 i=true) (v : x.2 j=true) :
    (j-i).natAbs + min i.natAbs j.natAbs ≤ t := by
  induction t generalizing x i j with
  | zero =>
    obtain rfl : blank s=x := Option.some.inj h
    exact absurd u (by change ¬false=true;decide)
  | succ t ih =>
    change (run M (blank s) t).bind (step M)=some x at h
    obtain ⟨y,path,g⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a,b,eq,fr⟩ := bounds path
    unfold step at g
    obtain ⟨⟨bit,r,q⟩,_,e⟩ := Option.map_eq_some_iff.mp g
    subst x
    let d : ℤ := if r then 1 else -1
    have ds : d=1 ∨ d= -1 := by unfold d;split <;> simp
    change (if i+d=0 then bit else y.2 (i+d))=true at u
    change (if j+d=0 then bit else y.2 (j+d))=true at v
    split at u <;> split at v
    · omega
    · have := fr _ v; omega
    · have := fr _ u; omega
    have z := ih path (i+d) (j+d) u v
    rw [show j+d-(i+d)=j-i by omega] at z
    omega

theorem shortRadiusLower {k : ℕ} {M : Machine k} {s : Fin k} {t : ℕ}
    {x : Config k} {q : Fin 17} (h : run M (blank s) t=some x)
    (w : Within (q,x.2) 3) (v : Enters (q,x.2)) : 9≤t := by
  have c := necessary _ w v
  exact distance h (-3) 3 c.1 c.2.1

def brush (b d : Bool) (s : Fin 17) : Row 17 := (some (b,d,s),some (b,d,s))

def nine : Machine 17
  | 0 => brush true true 1
  | 1 => brush true true 2
  | 2 => brush false true 3
  | 3 => brush false true 4
  | 4 => brush false true 5
  | 5 => brush true true 6
  | 6 => brush true false 7
  | 7 => brush true false 8
  | 8 => brush false false 0
  | _ => (none,none)

theorem shortRadiusSharp : run nine (blank 0) 9=some four ∧ Within four 3 ∧ Enters four := by
  refine ⟨?_,fourNear,attainFour.2.2⟩
  have e : view (⟨0,[],false,[]⟩ : Tape 17) = blank 0 := by
    refine Prod.ext rfl ?_
    funext i
    cases i with
    | negSucc j => rfl
    | ofNat j => cases j <;> rfl
  rw [←e,←normalized four fourNear]
  exact iterate_sound (by decide +kernel)

end TM17.Next.Pocket
#print axioms TM17.Next.Pocket.distance
#print axioms TM17.Next.Pocket.shortRadiusLower
#print axioms TM17.Next.Pocket.shortRadiusSharp
