import Route68
import Tables44
/-! The two internal destinations permitted by R44's local operation
both produce infinite computations on the very same unit input.
We use the extra index 17 only to interface with the R64 window lemma.
No transition reads or targets this index in either application. -/
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 24000
namespace Goldbach18.Route68
open Clean44 Cross49 Patch60 Drift64
variable {k : ℕ} {M : Machine k} (c : Wires M)
def model (r : Fin 18) : Machine 18 := fun s =>
  match s.val with
  | 0 => (some (true,true,0),some (true,true,10))
  | 1 => (some (false,false,12),some (false,true,1))
  | 2 => (some (false,false,15),some (true,false,2))
  | 3 => (none,some (false,true,16))
  | 4 => (none,some (false,false,9))
  | 5 => (some (false,true,5),some (true,false,12))
  | 6 => (some (false,false,6),some (true,false,7))
  | 7 => (some (false,false,7),some (false,false,8))
  | 8 => (some (false,true,0),some (true,true,11))
  | 9 => (some (true,false,15),some (true,false,9))
  | 10 => (some (true,true,13),some (true,true,15))
  | 11 => (some (false,true,11),some (true,true,5))
  | 12 => (some (true,false,6),some (true,true,r))
  | 13 => (some (false,true,13),some (false,true,1))
  | 14 => (some (false,true,3),some (true,true,12))
  | 15 => (some (false,true,14),some (true,false,2))
  | 16 => (some (true,false,4),some (true,true,16))
  | _ => (none,none)

def link (s : Fin 18) : Fin k :=
  match s.val with
  | 0 => c.qA
  | 1 => c.qB
  | 2 => c.z
  | 3 => c.u
  | 4 => c.w
  | 5 => c.qF
  | 6 => c.qG
  | 7 => c.qH
  | 8 => c.qI
  | 9 => c.y
  | 10 => c.qK
  | 11 => c.qL
  | 12 => c.qM
  | 13 => c.qN
  | 14 => c.qO
  | 15 => c.qX
  | 16 => c.v
  | _ => c.qO

theorem follows (r : Fin 18) (h : act M c.qM true=some (true,true,link c r)) :
    Extends (model r) M (link c) := by
  intro s b w d t eq
  fin_cases s <;> cases b
  · change some (true,true,0)=some (w,d,t) at eq
    cases eq;exact c.cA0
  · change some (true,true,10)=some (w,d,t) at eq
    cases eq;exact c.cA1
  · change some (false,false,12)=some (w,d,t) at eq
    cases eq;exact c.cB0
  · change some (false,true,1)=some (w,d,t) at eq
    cases eq;exact c.cB1
  · change some (false,false,15)=some (w,d,t) at eq
    cases eq;exact c.zback
  · change some (true,false,2)=some (w,d,t) at eq
    cases eq;exact c.zleft
  · contradiction
  · change some (false,true,16)=some (w,d,t) at eq
    cases eq;exact c.u1
  · contradiction
  · change some (false,false,9)=some (w,d,t) at eq
    cases eq;exact c.w1
  · change some (false,true,5)=some (w,d,t) at eq
    cases eq;exact c.cF0
  · change some (true,false,12)=some (w,d,t) at eq
    cases eq;exact c.cF1
  · change some (false,false,6)=some (w,d,t) at eq
    cases eq;exact c.cG0
  · change some (true,false,7)=some (w,d,t) at eq
    cases eq;exact c.cG1
  · change some (false,false,7)=some (w,d,t) at eq
    cases eq;exact c.cH0
  · change some (false,false,8)=some (w,d,t) at eq
    cases eq;exact c.cH1
  · change some (false,true,0)=some (w,d,t) at eq
    cases eq;exact c.cI0
  · change some (true,true,11)=some (w,d,t) at eq
    cases eq;exact c.cI1
  · change some (true,false,15)=some (w,d,t) at eq
    cases eq;exact c.y0
  · change some (true,false,9)=some (w,d,t) at eq
    cases eq;exact c.y1
  · change some (true,true,13)=some (w,d,t) at eq
    cases eq;exact c.cK0
  · change some (true,true,15)=some (w,d,t) at eq
    cases eq;exact c.cK1
  · change some (false,true,11)=some (w,d,t) at eq
    cases eq;exact c.cL0
  · change some (true,true,5)=some (w,d,t) at eq
    cases eq;exact c.cL1
  · change some (true,false,6)=some (w,d,t) at eq
    cases eq;exact c.cM0
  · change some (true,true,r)=some (w,d,t) at eq
    cases eq;exact h
  · change some (false,true,13)=some (w,d,t) at eq
    cases eq;exact c.cN0
  · change some (false,true,1)=some (w,d,t) at eq
    cases eq;exact c.cN1
  · change some (false,true,3)=some (w,d,t) at eq
    cases eq;exact c.o0
  · change some (true,true,12)=some (w,d,t) at eq
    cases eq;exact c.cO1
  · change some (false,true,14)=some (w,d,t) at eq
    cases eq;exact c.cX0
  · change some (true,false,2)=some (w,d,t) at eq
    cases eq;exact c.xleft
  · change some (true,false,4)=some (w,d,t) at eq
    cases eq;exact c.v0
  · change some (true,true,16)=some (w,d,t) at eq
    cases eq;exact c.v1
  · contradiction
  · contradiction

theorem loopB : Drift64.check (model 1) 1 6 1 true 2 0=true := by decide +kernel
theorem driftN : Drift64.check (model 13) 1 6 907 true 1 0=true := by decide +kernel

def Stops (M : Machine k) (o : Fin k) : Prop :=
  ∃ n y, run M (pair o 1 6) n=some y ∧ step M y=none

local instance (p q : ℕ) : Decidable (Change62.Terminates p q) := by unfold Change62.Terminates;infer_instance

lemma endless {A : Machine 18} {e : Fin 18 → Fin k} {n b : ℕ}
    (ext : Extends A M e) (ok : Drift64.check A 1 6 n true b 0=true) :
    ¬Stops M (e 14) := by
  rintro ⟨m,y,path,halt⟩
  simp only [Drift64.check] at ok
  split at ok
  · contradiction
  next x hx =>
    split at ok
    · contradiction
    next t ht =>
      obtain ⟨_,_,_,hb,a⟩ := of_decide_eq_true ok
      obtain ⟨i,u,lt,p⟩ := unbounded hx ht a hb (m+1)
      have q : run M (pair (e 14) 1 6) i=some
          (lift e (view (attach true (window x true 0) u))) := ext.run p
      obtain ⟨_,g,_⟩ := after halt path q
      omega

theorem outside (h : Stops M c.qO) :
    ∃ w t, act M c.qM true=some (w,true,t) ∧ t ∉ roles c := by
  cases eq : act M c.qM true with
  | none =>
    obtain ⟨n,g⟩ := c.test
    cases n with
    | zero =>
      have d : (0:ℕ)=2 := congrArg (fun t => t.left.length) (Option.some.inj g)
      contradiction
    | succ n =>
      have dead (j : ℕ) : iterate M (src c) (j+1)=none := by
        induction j with
        | zero =>
          change (act M c.qM true).map _=none
          rw [eq];rfl
        | succ j ih =>
          change (iterate M (src c) (j+1)).bind _=none
          rw [ih];rfl
      have neq := (dead n).symm.trans g
      contradiction
  | some m =>
    rcases m with ⟨w,d,t⟩
    cases d with
    | false => exact (leftBad c _ _ eq).elim
    | true =>
      refine ⟨w,t,rfl,?_⟩
      intro mem
      simp only [roles,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases w
      · exact no0A c eq
      · exact no1A c eq
      · exact no0B c eq
      · exact endless (follows c 1 eq) loopB h
      · exact no0C c eq
      · exact no1C c eq
      · exact no0D c eq
      · exact no1D c eq
      · exact no0E c eq
      · exact no1E c eq
      · exact no0F c eq
      · exact bounce c eq
      · exact no0G c eq
      · exact no1G c eq
      · exact no0H c eq
      · exact no1H c eq
      · exact no0I c eq
      · exact no1I c eq
      · exact no0J c eq
      · exact no1J c eq
      · exact no0K c eq
      · exact no1K c eq
      · exact no0L c eq
      · exact no1L c eq
      · exact no0M c eq
      · exact no1M c eq
      · exact no0N c eq
      · exact endless (follows c 13 eq) driftN h
      · exact no0O c eq
      · exact no1O c eq
      · exact no0P c eq
      · exact no1P c eq
      · exact no0Q c eq
      · exact no1Q c eq

/-- Just requiring a halt on C(1,6) forces an eighteenth role.
No boot, prescribed output, turn or bound on time is needed. -/
theorem minimum (h : Stops M c.qO) : 18 ≤ k := by
  obtain ⟨w,t,_,out⟩ := outside c h
  have ndp : (t::roles c).Nodup := List.nodup_cons.mpr ⟨out,distinct c⟩
  have le := Finset.card_le_univ (t::roles c).toFinset
  rw [List.toFinset_card_of_nodup ndp,Fintype.card_fin] at le
  exact le

theorem exclude (small : k ≤ 17) (z : Fin k) : ¬Valid M c.qO z := by
  intro v
  obtain ⟨n,_,path⟩ := v.units 6 (by decide)
  have bound := minimum c ⟨n,_,path,v.stops 7⟩
  omega

theorem small (bound : k ≤ 17) : ¬Stops M c.qO := by
  intro h
  have := minimum c h
  omega

theorem shiftLower (s : Shift M) (h : Stops M s.qO) : 18 ≤ k :=
  minimum (wires s) h

theorem original : pairRules board17 14 ∧ ¬Stops board17 14 :=
  ⟨rules17,small (wires ctl17) (by decide)⟩

end Goldbach18.Route68
#print axioms Goldbach18.Route68.original
#print axioms Goldbach18.Route68.shiftLower
#print axioms Goldbach18.Route68.loopB
#print axioms Goldbach18.Route68.driftN
#print axioms Goldbach18.Route68.follows
#print axioms Goldbach18.Route68.outside
#print axioms Goldbach18.Route68.minimum
#print axioms Goldbach18.Route68.exclude
