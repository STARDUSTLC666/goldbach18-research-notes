import HatchProbe
import HatchProgram
/-! Check the count against an explicit duplicate-free list of exactly
the ordered prime pairs of sum n. A separate two-delay experiment
recovers the least right summand of a successful row. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace TM17.Hatch
variable {n p q : ℕ}

def qualifies (n q : ℕ) := decide ((n-q).Prime ∧ q.Prime)
def pairs (n : ℕ) : List (ℕ × ℕ) :=
  ((List.range' 2 (n-3)).filter (qualifies n)).map (fun b => (n-b,b))

theorem nodup (n : ℕ) : (pairs n).Nodup := by
  unfold pairs List.Nodup
  rw [List.pairwise_map]
  apply List.Pairwise.imp _ (List.Pairwise.filter _ (List.nodup_range' _))
  intro a b ne eq
  exact ne (congrArg Prod.snd eq)

theorem mem : (p,q) ∈ pairs n ↔ p.Prime ∧ q.Prime ∧ p+q=n := by
  unfold pairs qualifies
  simp only [List.mem_map,List.mem_filter,List.mem_range',Nat.one_mul,
    decide_eq_true_eq,Prod.mk.injEq]
  constructor
  · rintro ⟨b,⟨⟨i,hi,e⟩,a,c⟩,rfl,rfl⟩
    exact ⟨a,c,by omega⟩
  · rintro ⟨a,b,eq⟩
    have := a.two_le
    have := b.two_le
    have e : n-q=p := by omega
    refine ⟨q,⟨⟨q-2,by omega,by omega⟩,?_,b⟩,e,rfl⟩
    rw [e]
    exact a

theorem lengthAux (len q n : ℕ) (e : len+1+q=n) :
    across hit (len+1) q = (List.range' q len).countP (qualifies n) := by
  induction len generalizing q with
  | zero => rfl
  | succ len ih =>
    rw [List.range'_succ,List.countP_cons,across,ih _ (by omega)]
    unfold hit qualifies
    simp only [decide_eq_true_eq,show n-q=len+2 by omega]
    exact Nat.add_comm _ _

theorem countLength (hn : 4≤n) : count n = (pairs n).length := by
  unfold count pairs
  rw [List.length_map,←List.countP_eq_length_filter,show n-2=n-3+1 by omega]
  exact lengthAux _ _ _ (by omega)

theorem fivePairCount (hn : 4≤n) :
    ∃ t, Stops (five n 4) t ∧ Stops (five n 6) (t+50*(pairs n).length) := by
  rw [←countLength hn]
  exact fiveTimes hn

/-- A single marker placed after a delayed row causes a successful
search to stop after 15 more steps. The timing slope in the delay
then measures the number of unsuccessful candidates. -/
def timed (n k : ℕ) := view (dock [] (packet k n (alarm 0 [])))

theorem successSlope (hn : 4≤n) (yes : Has n) :
    ∃ a b t, First n 2 a b ∧
      ∀ k, Stops (timed n k) (launchTime k n + (t+(b-2)*delay k)+15) := by
  obtain ⟨a,b,t,f,_,path⟩ := row hn yes
  refine ⟨a,b,t,f,fun k => ?_⟩
  have g := (dispatch hn k [] (alarm 0 [])).plus (path k [] _)
  exact pointStop (g.plus (alarmStop 0 _ []))

theorem failureSlope (hn : 4≤n) (bad : ¬ Has n) :
    ∃ t, ∀ k, Stops (timed n k) (launchTime k n + (t+(n-3)*delay k)) := by
  obtain ⟨t,_,path⟩ := failure hn bad
  exact ⟨t,fun k => pointStop ((dispatch hn k [] (alarm 0 [])).plus (path k [] _))⟩

theorem readFirst (hn : 4≤n) :
    ∃ u v, Stops (timed n 0) u ∧ Stops (timed n 1) v ∧
      ((¬ Has n ∧ v=u+20+12*(n-3)) ∨
        ∃ a b, First n 2 a b ∧ v=u+20+12*(b-2)) := by
  have gap : launchTime 1 n = launchTime 0 n + 20 := by
    unfold launchTime
    rw [show fillTime (1+1)=24 by rfl,show fillTime (0+1)=6 by rfl]
    omega
  have d0 : delay 0=0 := rfl
  have d1 : delay 1=12 := rfl
  by_cases yes : Has n
  · obtain ⟨a,b,t,f,path⟩ := successSlope hn yes
    refine ⟨_,_,path 0,path 1,.inr ⟨a,b,f,?_⟩⟩
    rw [gap,d0,d1]
    omega
  obtain ⟨t,path⟩ := failureSlope hn yes
  refine ⟨_,_,path 0,path 1,.inl ⟨yes,?_⟩⟩
  rw [gap,d0,d1]
  omega

end TM17.Hatch
#print axioms TM17.Hatch.nodup
#print axioms TM17.Hatch.mem
#print axioms TM17.Hatch.countLength
#print axioms TM17.Hatch.fivePairCount
#print axioms TM17.Hatch.readFirst
