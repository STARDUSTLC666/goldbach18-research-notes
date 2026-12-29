import BeaconOdd
import Sound
import SmallPrimes
/-! The finite upper-bound check is adapted from FoldInterval,
R75, STARDUSTLC666 (Apache-2.0). -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace TM17.Beacon.Bare
open TM17.Bits
private theorem midBits : area 128 256 3904 mini mid = true := by decide +kernel

private def lowMask := joined (fun q => 2^q) tiny

private theorem lowBits :
    ((joined (fun p => lowMask <<< p) tiny &&& (pattern 2 190 <<< 4)) ==
      (pattern 2 190 <<< 4)) = true := by decide +kernel

private theorem low {k : ℕ} (hk : k < 190)
    (h : ∀ p ∈ tiny, p.Prime) : rounded (4+2*k) := by
  obtain ⟨p,hp,hle,hb⟩ := covered_bit lowBits hk
  rw [lowMask, joined_bit] at hb
  obtain ⟨q,hq,he⟩ := hb
  rw [Nat.testBit_two_pow] at he
  have := of_decide_eq_true he
  exact ⟨p,q,h _ hp,h _ hq,by omega⟩

theorem shortRange {n : ℕ} (upper : n<8192) : ¬Bad n := by
  intro bad
  obtain ⟨lo,⟨k,eq⟩,miss⟩ := bad
  have pos : rounded n := by
    by_cases hl : n < 384
    · let k := (n-4)/2
      have a : k < 190 := by unfold k; omega
      have b : n = 4+2*k := by unfold k; omega
      rw [b]
      exact low a tiny_ok
    let k := (n-384)/2
    have a : k < 3904 := by unfold k; omega
    have b : n = 128+256+2*k := by unfold k; omega
    rw [b]
    exact area_ok (by decide) (by omega) mini_covers mid_ok midBits a
  obtain ⟨p,q,a,b,e⟩ := pos
  exact miss p q a b e.symm

theorem exceptions : ∀ a : Fin 4, ∀ s : Fin 17, exc a s=true →
    (a=2 ∧ s=12) ∨ (a=3 ∧ s=1) := by decide +kernel

def firstPair := input 2 12
def secondPair := input 3 1

theorem one : step machine firstPair = some secondPair := by
  change some (advanceView firstPair (true,true,1))=_
  apply congrArg some
  apply Prod.ext
  · rfl
  funext i
  change (if i+1=0 then true else pat 2 (i+1))=pat 3 i
  split
  · rw [show i= -1 by omega];rfl
  simp only [pat,decide_eq_decide]
  change 2≤(i+1+2)%4 ↔ 2≤(i+3)%4
  omega

theorem two : step machine secondPair = some firstPair := by
  change some (advanceView secondPair (true,false,12))=_
  apply congrArg some
  apply Prod.ext
  · rfl
  funext i
  change (if i+ -1=0 then true else pat 3 (i+ -1))=pat 2 i
  split
  · rw [show i=1 by omega];rfl
  simp only [pat,decide_eq_decide]
  change 2≤(i+ -1+3)%4 ↔ 2≤(i+2)%4
  omega

theorem survive (t : ℕ) : run machine firstPair t ≠ none ∧ run machine secondPair t ≠ none := by
  induction t with
  | zero => exact ⟨by simp [run],by simp [run]⟩
  | succ t ih =>
    rw [Nat.add_comm t 1,run_add,run_add machine secondPair]
    change (step machine firstPair).bind _≠none ∧ (step machine secondPair).bind _≠none
    rw [one,two,Option.bind_some,Option.bind_some]
    exact ih.symm

theorem classify (a : Fin 4) (s : Fin 17) (t : ℕ) :
    HaltAt (input a s) t ↔ exc a s=false ∧ t=stopTime a s := by
  cases e : exc a s with
  | false =>
    have g := (stops a s e).2
    exact ⟨fun h => ⟨rfl,Switch.unique h g⟩, fun h => h.2.symm ▸ g⟩
  | true =>
    have no : run machine (input a s) (t+1) ≠ none := by
      rcases exceptions a s e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact (survive _).1
      exact (survive _).2
    exact iff_of_false (fun h => no (haltIff.mp h).2) (fun h => by cases h.1)

theorem latest : HaltAt (input 2 9) 2238 ∧
    ∀ a s t, HaltAt (input a s) t → t≤2238 := by
  refine ⟨(classify 2 9 _).mpr ⟨rfl,rfl⟩,?_⟩
  intro a s t hit
  obtain ⟨h,rfl⟩ := (classify a s t).mp hit
  exact (stops _ _ h).1

theorem tooEarly {a s t} (hit : HaltAt (input a s) t) :
    ¬∃ n, Bad n ∧ n≤2*t+4 := by
  rintro ⟨n,b,h⟩
  have := latest.2 a s t hit
  exact shortRange (by omega) b

/-- Even allowing the choice of *any* of these phases and entries,
a witness meeting both requirements would entail Goldbach itself. -/
theorem exactScope :
    (∃ a s, ((∃ t, HaltAt (input a s) t) ↔ (∃ n, Bad n)) ∧
      (∀ t, HaltAt (input a s) t → ∃ n, Bad n ∧ n≤2*t+4)) ↔
      ¬∃ n, Bad n := by
  constructor
  · rintro ⟨a,s,h,b⟩ bad
    obtain ⟨t,hit⟩ := h.mpr bad
    exact tooEarly hit (b t hit)
  intro no
  have live (t : ℕ) : ¬HaltAt (input 2 12) t :=
    fun h => (survive (t+1)).1 (haltIff.mp h).2
  exact ⟨2,12,iff_of_false (by rintro ⟨t,h⟩;exact live t h) no,fun t h => (live t h).elim⟩

end TM17.Beacon.Bare
#print axioms TM17.Beacon.Bare.classify
#print axioms TM17.Beacon.Bare.latest
#print axioms TM17.Beacon.Bare.tooEarly
#print axioms TM17.Beacon.Bare.exactScope
