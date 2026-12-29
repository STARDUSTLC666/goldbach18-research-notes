import OverlapClock
import ColorCore
/-! A one-cell cut at K0 makes the displayed period provably least.
The cut is a proof device only. The real machine is unchanged.
Adapted from OverlapPair and OverlapEdge. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace TM17.Overlap
open Split (mark testTime)
variable {n a t : ℕ}

def cut : Machine 17 := fun s => if s=10 then (none,(board s).2) else board s
def code : ColorCore.Code := ⟨true,true,false,false,true,true⟩
def labels : ColorCore.Labels 17 := ⟨4,1,3,5,6,7,8,0,11,12,13⟩
theorem rules : ColorCore.Rules code labels cut := by constructor <;> rfl

theorem cutTest (hn : 2≤n) (l r : Bits) :
    Go cut (testTime n) (focus n l r) (gate n (mark n) l r) := by
  have g : Go cut (testTime n) (trial (n-2) 0 l r) (gate n (mark n) l r) :=
    (ColorCore.test rules hn l r).2
  unfold trial at g
  rw [show n-2+1=n-1 by omega] at g
  exact g

theorem cutLocate (ha : a+1≤n) (l r : Bits) :
    Go cut (a+1) (gate n (a+1) l r) (scan n l r) := by
  let x := one (n-(a+1)+1) (false::l)
  have shift : Go cut 1 (gate n (a+1) l r)
      (R 10 (true::x) (one a (false::r))) := rfl
  have sweep := Go.sweepR (show act cut 10 true=some (true,true,10) from rfl)
    a (true::x) (false::r)
  change Go cut _ _ (R 10 (one a (one (n-(a+1)+1+1) (false::l))) _) at sweep
  unfold one at sweep
  rw [rep_add,show a+(n-(a+1)+1+1)=n+1 by omega] at sweep
  exact (shift.plus sweep).time (by omega)

theorem cutHome (hn : 3≤n) (l r : Bits) :
    Go cut (2*n+5) (returning n (false::l) r) (focus (n-1) (false::l) r) := by
  obtain ⟨k,rfl⟩ : ∃ k,n=k+3 := ⟨n-3,by omega⟩
  have sweep := Go.sweepL (show act cut 9 true=some (true,false,9) from rfl)
    (k+3) (false::false::l) (false::r)
  let x := false::true::false::false::l
  have turn : Go cut 7 (L 9 (false::false::l) (one (k+3) (false::r)))
      (R 1 x (one (k+1) (false::r))) := rfl
  have back := Go.sweepR (show act cut 1 true=some (true,true,1) from rfl)
    (k+1) x (false::r)
  exact ((sweep.plus turn).plus back).time (by omega)

def after (n : ℕ) (l r : Bits) := R (k:=17) 15 (false::one (n+1) (false::false::l)) (false::r)

theorem cutCircuit (hn : 4≤n) (he : 2∣n) (l r : Bits) :
    Go cut (period n-1) (after n l r) (anchor n l r) := by
  have back := cutHome (by omega : 3≤n+1) l (false::r)
  have start : iterate cut (after n l r) 3 =
      iterate cut (returning (n+1) (false::l) (false::r)) 1 := rfl
  have g : Go cut (2+(2*(n+1)+5)) (after n l r) (focus (n+1-1) (false::l) (false::r)) := by
    have eq (k : ℕ) : iterate cut (after n l r) (3+k) =
        iterate cut (returning (n+1) (false::l) (false::r)) (1+k) := by
      induction k with
      | zero => exact start
      | succ k ih =>
        change (iterate cut (after n l r) (3+k)).bind (finiteStep cut)=
          (iterate cut (returning (n+1) (false::l) (false::r)) (1+k)).bind (finiteStep cut)
        rw [ih]
    unfold Go
    rw [show 2+(2*(n+1)+5)=3+(2*(n+1)+4) by omega,eq,show 1+(2*(n+1)+4)=2*(n+1)+5 by omega]
    exact back
  rw [Nat.add_sub_cancel] at g
  have h := g.plus (cutTest (by omega : 2≤n) (false::l) (false::r))
  have m := (test (by omega : 2≤n) l r).1
  have nz : mark n≠0 := fun e => (Nat.prime_def_lt'.mp (m.zero.mp e)).2 2
    (by decide) (by omega) he
  have := m.proper
  obtain ⟨a,e⟩ : ∃ a,mark n=a+1 := ⟨mark n-1,by omega⟩
  rw [e] at h
  exact (h.plus (cutLocate (show a+1≤n by omega) _ _)).time (by unfold period;omega)

theorem survives {t : ℕ} {x c : Config 17} (g : run cut x t=some c) :
    run board x t=some c := by
  induction t generalizing c with
  | zero => exact g
  | succ t ih =>
    rw [run_add] at g ⊢
    cases e : run cut x t with
    | none => rw [e] at g;contradiction
    | some z =>
      rw [e,Option.bind_some] at g
      rw [ih e,Option.bind_some]
      change step cut z=some c at g
      change step board z=some c
      have hm : ∀ s b, act cut s b=none ∨ act cut s b=act board s b := by decide +kernel
      have eq : act cut z.1 (z.2 0)=act board z.1 (z.2 0) := by
        rcases hm z.1 (z.2 0) with h|h
        · have v : step cut z=none := Option.map_eq_none_iff.mpr h
          rw [v] at g;contradiction
        exact h
      unfold step at g ⊢
      unfold act at eq
      simpa only [eq] using g

theorem minimal (hn : 4≤n) (he : 2∣n) (l r : Bits) (pos : 0<t)
    (eq : run board (view (anchor n l r)) t=some (view (anchor n l r))) :
    period n≤t := by
  by_contra! small
  have g := iterate_sound (cutCircuit hn he l r)
  rw [show t=1+(t-1) by omega,run_add] at eq
  have one : Go board 1 (anchor n l r) (after n l r) := rfl
  rw [iterate_sound one] at eq
  change run board (view (after n l r)) (t-1)=some (view (anchor n l r)) at eq
  have f : run cut (view (after n l r)) t=
      (run cut (view (after n l r)) (t-1)).bind (step cut) := by
    conv => lhs; rw [show t=(t-1)+1 by omega]
    rfl
  rw [show period n-1=t+(period n-1-t) by omega,run_add,f] at g
  cases e : run cut (view (after n l r)) (t-1) with
  | none => rw [e] at g;contradiction
  | some z =>
    have e' := survives e
    rw [eq] at e'
    have et := Option.some.inj e'
    subst z
    have stop : step cut (view (anchor n l r))=none := rfl
    rw [e,Option.bind_some,stop] at g
    contradiction

theorem gap {s t : ℕ} (lt : s<t)
    (eq : run board (view seed) s=run board (view seed) t)
    (fst : First n) : period n≤t-s := by
  obtain ⟨u,_,all⟩ := atFirst fst
  let a := u+s*period n
  have start : run board (view seed) a=some (view (anchor n [] [])) := all s
  have le : s≤a := by
    have lo := Nat.mul_le_mul_left s (show 1≤period n from positive n)
    rw [Nat.mul_one] at lo
    unfold a
    omega
  have future : run board (view seed) (a+(t-s)) = run board (view seed) a := by
    rw [show a+(t-s)=t+(a-s) by omega,run_add,←eq,←run_add,show s+(a-s)=a by omega]
  rw [run_add,start] at future
  exact minimal (by have := fst.1.1;omega) fst.1.2.1 [] [] (by omega) future

theorem cubicGap {s t : ℕ} {c : Config 17} (lt : s<t)
    (first : run board (view seed) s=some c) (second : run board (view seed) t=some c) :
    ∃ n, (Bad n ∨ TwinsOnly n) ∧ n^3+6*n^2+20*n+60≤6*(t-s) := by
  obtain ⟨m,bad,_⟩ := timedFail ⟨s,c,lt,first,second⟩
  obtain ⟨n,fst,_⟩ := least bad
  have hn := fst.1.1
  refine ⟨n,separate.mp fst.1,?_⟩
  rw [←cubic (by omega) fst.1.2.1]
  exact Nat.mul_le_mul_left 6 (gap lt (first.trans second.symm) fst)

end TM17.Overlap
#print axioms TM17.Overlap.minimal
#print axioms TM17.Overlap.gap
#print axioms TM17.Overlap.cubicGap
