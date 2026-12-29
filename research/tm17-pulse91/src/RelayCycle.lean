import RelayTriple
/-! A genuinely exhausted row reaches a single block. Its size
parameter is even, forcing a positive divisor marker and a cycle. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace TM17.Relay
open Split (mark testTime)

def single (n : ℕ) (l r : Bits) :=
  L (k:=17) 15 (false::false::l) (field n (false::r))
def joinTime (q : ℕ) := 16+(q+1+4+(q+3))
def period (n : ℕ) := 7+(n-1)+testTime n+(mark n+4+n)

theorem joined (q : ℕ) (l r : Bits) :
    Go table (joinTime q) (pair 1 q l r) (single (q+3) l r) :=
  (fuse q l (false::r)).plus
    (outside (n:=q+3) (a:=q+1) (by omega) (by omega) (false::l) r)

theorem repeatBlock {n : ℕ} (big : 4≤n) (even : 2∣n) (l r : Bits) :
    Go table (period n) (single n l r) (single n l r) := by
  have bad : ¬n.Prime := fun e => (Nat.prime_def_lt'.mp e).2 2 (by omega) (by omega) even
  obtain ⟨ha,le⟩ := positive (by omega) bad
  have pre : Go table (7+(n-1)) (single n l r) (trial n (false::l) (false::r)) := by
    obtain ⟨k,rfl⟩ : ∃ k,n=k+2 := ⟨n-2,by omega⟩
    let x := true::true::false::false::l
    let y := false::false::r
    have a : Go table 7 (single (k+2) l r) (R 1 x (one (k+1) y)) := rfl
    exact a.plus (Go.sweepR (show act table 1 true=some (false,true,1) from rfl)
      (k+1) x y)
  have g := (test (n:=n) (by omega) (false::l) (false::r)).2
  exact (pre.plus g).plus (outside ha le (false::l) r)

theorem cycle (q : ℕ) (even : 2 ∣ 1+q) (l r : Bits) :
    Run1 table (pair 1 q l r) (single (q+3) l r) ∧
    Run1 table (single (q+3) l r) (single (q+3) l r) :=
  ⟨Run1.ofGo (by unfold joinTime;omega) (joined q l r),
    Run1.ofGo (by unfold period;omega) (repeatBlock (n:=q+3) (by omega) (by omega) l r)⟩

theorem total : ∀ s : Fin 17, ∀ b, (act table s b).isSome=true := by decide +kernel

end TM17.Relay
#print axioms TM17.Relay.joined
#print axioms TM17.Relay.repeatBlock
#print axioms TM17.Relay.cycle
#print axioms TM17.Relay.total
