import Upstream
import Target17
/-!
# A 17-state total program and its step-by-step correspondence
The transition table is obtained by identifying E with M in the accepted
program of skayla2007 with OpenAI Codex. R takes the old index 4.
The new program never encounters an undefined instruction. See NOTICE.
1RK1RA_0LM0RB_1LB0RC_1RO1LO_1LP1RC_1LM0RF_1LG0LH_1LH1LI_0RA1RL_0RJ1RE_0RD1RN_1RF0RL_0LG1RB_0RB0RN_1LQ1RM_0LJ1LP_0LP1LQ
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace TM17.Fold
open GB18FixedTape
open GB18Fixed.Relative (view_run)

def program : Machine 17
  | 0 => (some (true,true,10),some (true,true,0))
  | 1 => (some (false,false,12),some (false,true,1))
  | 2 => (some (true,false,1),some (false,true,2))
  | 3 => (some (true,true,14),some (true,false,14))
  | 4 => (some (true,false,15),some (true,true,2))
  | 5 => (some (true,false,12),some (false,true,5))
  | 6 => (some (true,false,6),some (false,false,7))
  | 7 => (some (true,false,7),some (true,false,8))
  | 8 => (some (false,true,0),some (true,true,11))
  | 9 => (some (false,true,9),some (true,true,4))
  | 10 => (some (false,true,3),some (true,true,13))
  | 11 => (some (true,true,5),some (false,true,11))
  | 12 => (some (false,false,6),some (true,true,1))
  | 13 => (some (false,true,1),some (false,true,13))
  | 14 => (some (true,false,16),some (true,true,12))
  | 15 => (some (false,false,9),some (true,false,15))
  | _ => (some (false,false,15),some (true,false,16))

def label (s : Fin 18) : Fin 17 :=
  if s=4 then 12 else if s=17 then 4 else ⟨s.val%17,Nat.mod_lt _ (by decide)⟩

def project (x : Config 18) : Config 17 := (label x.1,x.2)

theorem sameMove (s : Fin 18) (b : Bool) (w d : Bool) (q : Fin 18)
    (h : act GB18Fixed.Relative.table s b=some (w,d,q)) :
    act program (label s) b=some (w,d,label q) := by
  have cases18 : ∀ i : Fin 18, ∀ c : Bool,
      (act GB18Fixed.Relative.table i c).map (fun (u,v,t) => (u,v,label t)) =
        act program (label i) c ∨ act GB18Fixed.Relative.table i c=none := by decide +kernel
  have a := cases18 s b
  rw [h] at a
  exact (a.resolve_right (by simp)).symm

theorem projectStep {x y : Config 18}
    (h : step GB18Fixed.Relative.table x=some y) :
    step program (project x)=some (project y) := by
  unfold step at h ⊢
  obtain ⟨⟨w,d,q⟩,e,rfl⟩ := Option.map_eq_some_iff.mp h
  have u := sameMove x.1 (x.2 0) w d q e
  exact Option.map_eq_some_iff.mpr ⟨(w,d,label q),u,rfl⟩

theorem projectRun {x y : Config 18} {t : ℕ}
    (h : run GB18Fixed.Relative.table x t=some y) :
    run program (project x) t=some (project y) := by
  induction t generalizing y with
  | zero =>
    obtain rfl := Option.some.inj h
    rfl
  | succ t ih =>
    change (run GB18Fixed.Relative.table x t).bind _ = some y at h
    obtain ⟨z,f,g⟩ := Option.bind_eq_some_iff.mp h
    change (run program (project x) t).bind (step program) = _
    rw [ih f,Option.bind_some]
    exact projectStep g

def tape (x : Blank.Config) : Config 17 :=
  project (GB18Fixed.Relative.view (Blank.Physical.embed 0 x))

theorem location (x : Blank.Config) (h : ℤ) :
    project (GB18Fixed.Relative.view (Blank.Physical.embed h x))=tape x := by
  refine Prod.ext rfl ?_
  funext i
  change GB18FixedTape.IntegerTape.symbol x.left x.right (h+i-h)=
    GB18FixedTape.IntegerTape.symbol x.left x.right (0+i-0)
  rw [show h+i-h=0+i-0 by omega]

theorem lift {x y : Blank.Config} {t : ℕ} (h : Blank.run x t=some y) :
    run program (tape x) t=some (tape y) := by
  rcases Blank.Physical.liftRun t x 0 with ⟨z,j,e,a⟩|⟨e,_⟩
  · rw [h] at e
    obtain rfl := Option.some.inj e
    have path := view_run (Blank.Physical.embed 0 x) t
    rw [a,Option.map_some] at path
    have g := projectRun path
    rw [location,location] at g
    exact g
  · rw [h] at e
    contradiction

abbrev pair (p q : ℕ) := tape (Blank.pair p q)
abbrev stage (n : ℕ) := pair (n-3) 3
def start : Config 17 := blank 0
def trace (t : ℕ) := run program start t

theorem boot : trace 58=some (stage 6) := by
  have h := lift Blank.boot
  unfold tape at h
  rw [Blank.Physical.blank] at h
  exact h

theorem total : ∀ i : Fin 17, ∀ b : Bool, (act program i b).isSome=true := by decide +kernel

theorem alive (t : ℕ) : ∃ x, trace t=some x := by
  induction t with
  | zero => exact ⟨start,rfl⟩
  | succ t ih =>
    obtain ⟨x,h⟩ := ih
    change ∃ y, (trace t).bind (step program)=some y
    rw [h,Option.bind_some]
    obtain ⟨m,g⟩ := Option.isSome_iff_exists.mp (total x.1 (x.2 0))
    unfold act at g
    unfold step
    dsimp only
    rw [g]
    exact ⟨_,rfl⟩

theorem neverHalt (t : ℕ) : ¬Rows.HaltAt program start t := by
  rintro ⟨x,e,d⟩
  obtain ⟨y,f⟩ := alive (t+1)
  change (run program start t).bind _ = some y at f
  rw [e,Option.bind_some,d] at f
  contradiction

end TM17.Fold
#print axioms TM17.Fold.projectRun
#print axioms TM17.Fold.lift
#print axioms TM17.Fold.boot
#print axioms TM17.Fold.neverHalt

