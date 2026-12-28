import Sound
import BitRange0
import BitRange1
import BitRange2
import BitRange3
import BitRange4
import BitRange5
import BitRange6
import BitRange7
import BitRange8
import BitRange9
import BitRange10
import BitRange11
import BitRange12
import BitRange13
import BitRange14
import BitRange15
import BitRange16
import BitRange17

/-! Finite cutoff for the Long17 candidate, conditional on the separate
small-prime certificates in PrimeLists. No infinite assertion is made. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 1000000
namespace TM17.Bits

private def checked (n : ℕ) := ∀ i < n, area (6144+i*524288) 2048 262144 ds ps = true

private theorem zero : checked 0 := by
  intro i hi
  omega

private theorem extend {n : ℕ} (h : checked n)
    (hk : area (6144+n*524288) 2048 262144 ds ps = true) : checked (n+1) := by
  intro i hi
  by_cases e : i = n
  · exact e.symm ▸ hk
  exact h i (by omega)

private theorem high : checked 72 :=
  (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend (extend zero ok0) ok1) ok2) ok3) ok4) ok5) ok6) ok7) ok8) ok9) ok10) ok11) ok12) ok13) ok14) ok15) ok16) ok17) ok18) ok19) ok20) ok21) ok22) ok23) ok24) ok25) ok26) ok27) ok28) ok29) ok30) ok31) ok32) ok33) ok34) ok35) ok36) ok37) ok38) ok39) ok40) ok41) ok42) ok43) ok44) ok45) ok46) ok47) ok48) ok49) ok50) ok51) ok52) ok53) ok54) ok55) ok56) ok57) ok58) ok59) ok60) ok61) ok62) ok63) ok64) ok65) ok66) ok67) ok68) ok69) ok70) ok71)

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

theorem cutoff_of_tables
    (hds : covers ds 6110) (hps : ∀ p ∈ ps, p.Prime)
    (hmini : covers mini 100) (hmid : ∀ p ∈ mid, p.Prime)
    (htiny : ∀ p ∈ tiny, p.Prime)
    (n : ℕ) (hn : 4 ≤ n) (hu : n ≤ 37283398) (he : n%2=0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p+q := by
  by_cases hl : n < 384
  · let k := (n-4)/2
    have a : k < 190 := by unfold k; omega
    have b : n = 4+2*k := by unfold k; omega
    rw [b]
    exact low a htiny
  by_cases hm : n < 8192
  · let k := (n-384)/2
    have a : k < 3904 := by unfold k; omega
    have b : n = 128+256+2*k := by unfold k; omega
    rw [b]
    exact area_ok (by decide) (by omega) hmini hmid midBits a
  let i := (n-8192)/524288
  let k := ((n-8192)%524288)/2
  have a : k < 262144 := by unfold k; omega
  have b : n = 6144+i*524288+2048+2*k := by unfold i k; omega
  have c : i < 72 := by unfold i; omega
  rw [b]
  exact area_ok (by omega) (by omega) hds hps (high i c) a

#print axioms cutoff_of_tables
end TM17.Bits

