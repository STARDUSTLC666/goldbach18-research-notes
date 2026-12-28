import Rigid17
import Sound
import SmallPrimes
/-! Short interval for the halting bound only. -/
set_option autoImplicit false
namespace TM17.Fold
open Bits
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

theorem shortRange {n : ℕ} (upper : n<8192) : ¬Rows.Bad n := by
  intro bad
  obtain ⟨lo,ev,miss⟩ := (Rows.badIff n).mp bad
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
  exact miss ⟨p,q,a,b,e.symm⟩

theorem recordedHorizon : ∃ t, trace t = some (stage 8192) :=
  enters (by decide) (by decide) (fun _ lt => shortRange lt)

theorem noEarlyHalt {k : ℕ} {M : Machine k} {s : Fin k} (ok : Rows.BlankSpec M s)
    {t : ℕ} (stop : Rows.HaltAt M (blank s) t) : 4094 ≤ t := by
  obtain ⟨n,b,bd⟩ := ok.2 t stop
  have : 8192 ≤ n := not_lt.mp fun h => shortRange h b
  omega

end TM17.Fold
#print axioms TM17.Fold.shortRange
#print axioms TM17.Fold.recordedHorizon
#print axioms TM17.Fold.noEarlyHalt
