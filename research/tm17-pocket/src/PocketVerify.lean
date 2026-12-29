import PocketWide
/-! Soundness of the check, including exact comparison of padded cells. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace TM17.Next.Pocket
open Cross
variable {a : Tape 17} {d : ℕ} {r : Bool}

def baseZero : Bits → Bool
  | [] => true
  | b::l => !b && baseZero l

def same : Bits → Bits → Bool
  | [], r => baseZero r
  | l, [] => baseZero l
  | b::l,c::r => (b==c) && same l r

theorem blanked {l : Bits} (h : baseZero l=true) : AllZero l := by
  induction l with
  | nil => exact allZero_nil
  | cons b l ih =>
    simp only [baseZero,Bool.and_eq_true,Bool.not_eq_true'] at h
    rw [h.1];exact allZero_cons (ih h.2)

theorem sameAt {l w : Bits} (h : same l w=true) (i : ℕ) :
    l[i]?.getD false=w[i]?.getD false := by
  induction l generalizing w i with
  | nil =>
    rw [same] at h
    exact (blanked h i).symm
  | cons b l ih =>
    cases w with
    | nil =>
      change baseZero (b :: l)=true at h
      exact blanked h i
    | cons c w =>
      simp only [same,Bool.and_eq_true,beq_iff_eq] at h
      cases i with
      | zero => rw [h.1];rfl
      | succ i => exact ih h.2 i

def equivalent (a b : Tape 17) := decide (a.s=b.s ∧ a.here=b.here) &&
  same a.left b.left && same a.right b.right

theorem matchTape {b : Tape 17} (h : equivalent a b=true) : view a=view b := by
  simp only [equivalent,Bool.and_eq_true,decide_eq_true_eq] at h
  refine Prod.ext h.1.1.1 ?_
  funext i
  cases i with
  | negSucc j => exact sameAt h.1.2 j
  | ofNat j =>
    cases j with
    | zero => exact h.1.1.2
    | succ j => exact sameAt h.2 j

theorem slimBad (h : slim a=true) : ¬Live (view a) := by
  suffices ∃ l p, equivalent a (stalled l p [])=true by
    obtain ⟨l,p,e⟩ := this
    rw [matchTape e]
    exact stalledDead _ _
  simp only [slim,decide_eq_true_eq,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨[false],0,by decide +kernel⟩
  · exact ⟨[true],0,by decide +kernel⟩
  · exact ⟨[],1,by decide +kernel⟩
  · exact ⟨[],2,by decide +kernel⟩
  · exact ⟨[],2,by decide +kernel⟩
  · exact ⟨[false],2,by decide +kernel⟩
  · exact ⟨[false],2,by decide +kernel⟩
  · exact ⟨[false,false],2,by decide +kernel⟩
  · exact ⟨[false,false,false],2,by decide +kernel⟩
  · exact ⟨[true],2,by decide +kernel⟩
  · exact ⟨[],3,by decide +kernel⟩
  · exact ⟨[],3,by decide +kernel⟩
  · exact ⟨[false],3,by decide +kernel⟩
  · exact ⟨[false],3,by decide +kernel⟩
  · exact ⟨[false,false],3,by decide +kernel⟩
  · exact ⟨[],4,by decide +kernel⟩
  · exact ⟨[],4,by decide +kernel⟩
  · exact ⟨[],4,by decide +kernel⟩
  · exact ⟨[false],4,by decide +kernel⟩
  · exact ⟨[],5,by decide +kernel⟩
  · exact ⟨[],5,by decide +kernel⟩
  · exact ⟨[],6,by decide +kernel⟩
  · exact ⟨[false],7,by decide +kernel⟩
  · exact ⟨[false],7,by decide +kernel⟩

theorem trappedBad (h : trapped a=true) : ¬Live (view a) := by
  obtain ⟨s,v,p,g,b⟩ := of_decide_eq_true h
  have loop (j : ℕ) : run machine (view a) (2*j)=some (view a) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Nat.mul_succ];exact further ih (iterate_sound p)
  intro live
  obtain ⟨t,_,y,u,w⟩ := live 0
  rw [show t=2*(t/2)+t%2 by omega,run_add,loop,Option.bind_some] at u
  rcases (show t%2=0 ∨ t%2=1 by omega) with e|e
  · rw [e] at u
    have eq : view a=y := Option.some.inj u
    rw [←eq] at w
    rcases w with z|⟨n,hn,_,f⟩
    · exact absurd (s.symm.trans z.1) (by decide)
    obtain ⟨k,rfl⟩ : ∃ k,n=k+6 := ⟨n-6,by omega⟩
    rcases v with v|v|v
    · have q : a.left[0]?.getD false=true := congrArg (fun z : X => z.2 (.negSucc 0)) f
      exact absurd (v.symm.trans q) (by decide)
    · have q : a.right[4]?.getD false=true := congrArg (fun z : X => z.2 5) f
      exact absurd (v.symm.trans q) (by decide)
    have q : a.right[6]?.getD false=true := congrArg (fun z : X => z.2 7) f
    exact absurd (v.symm.trans q) (by decide)
  rw [e,iterate_sound g] at u
  obtain rfl := Option.some.inj u
  rcases w with z|⟨n,_,_,f⟩
  · exact absurd (b.symm.trans z.1) (by decide)
  exact absurd (b.symm.trans (congrArg Prod.fst f)) (by change ¬(1:Fin 17)=12;decide)

theorem sixth : view startSix=view (lane 6 []) := by
  apply matchTape
  decide +kernel

theorem result (h : good a d r=true) : Enters (view a) ↔ r=true := by
  unfold good at h
  cases e : iterate machine a d with
  | none => rw [e] at h;contradiction
  | some b =>
    rw [e] at h
    have path := go (show Go machine d a b from e)
    cases r with
    | true =>
      have v : b=startSix := of_decide_eq_true h
      rw [v,sixth] at path
      exact iff_of_true ⟨3,3,by decide,by decide,by decide,path⟩ rfl
    | false =>
      have u : ¬Live (view b) := by
        simp only [Bool.false_eq_true,ite_false,Bool.or_eq_true] at h
        rcases h with (v|v)|v
        · exact valid v
        · exact trappedBad v
        exact slimBad v
      exact iff_of_false (fun g => u ((shift path).mp g.live)) (by decide)
end TM17.Next.Pocket
#print axioms TM17.Next.Pocket.result
