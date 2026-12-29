import Tape68
/-! Symmetry and parity for decreasing one summand. Either physical
side can be chosen as the decreasing summand. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace TM17.Cut

def hasPair (n : ℕ) := ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b=n
def live (n p : ℕ) :=
  ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b=n ∧ 3≤a ∧ 3≤b ∧ a≤p

def covers (n p : ℕ) := hasPair n → live n p
def hit (n p : ℕ) := p≤n ∧ p.Prime ∧ (n-p).Prime

variable {a b n p q : ℕ}

theorem primeEven (hp : p.Prime) (he : p%2=0) : p=2 := by
  have h := hp.two_le
  by_contra bad
  exact (Nat.prime_def_lt'.mp hp).2 2 (by omega) (by omega)
    (Nat.dvd_of_mod_eq_zero he)

theorem oddPair (hn : 6≤n) (he : 2∣n) (ha : a.Prime) (hb : b.Prime) (h : a+b=n) :
    3≤a ∧ 3≤b ∧ a%2=1 ∧ b%2=1 := by
  have la := ha.two_le
  have lb := hb.two_le
  have ao : a%2=0 → a=2 := primeEven ha
  have bo : b%2=0 → b=2 := primeEven hb
  omega

theorem coversFrom (hn : 6≤n) (he : 2∣n)
    (bound : n≤2*p+1 ∨ (n≤2*p+3 ∧ p%2=1)) : covers n p := by
  rintro ⟨a,b,ha,hb,h⟩
  obtain ⟨x,y,ax,by'⟩ := oddPair hn he ha hb h
  by_cases le : a≤p
  · exact ⟨a,b,ha,hb,h,x,y,le⟩
  exact ⟨b,a,hb,ha,by omega,y,x,by omega⟩

theorem ended (hp : p≤2) : ¬live n p := by
  rintro ⟨a,b,_,_,_,_,_,_⟩
  omega

theorem top (hn : 6≤n) (he : 2∣n) (h : hit n p) : live n p := by
  obtain ⟨le,pr,qr⟩ := h
  obtain ⟨x,y,_⟩ := oddPair hn he pr qr (show p+(n-p)=n by omega)
  exact ⟨_,_,pr,qr,by omega,x,y,le_rfl⟩

theorem lower (h : ¬hit n p) (x : live n p) : live n (p-1) := by
  obtain ⟨a,b,ha,hb,e,lo,hi,le⟩ := x
  have ne : a≠p := by
    rintro rfl
    exact h ⟨by omega,ha,by rwa [show n-a=b by omega]⟩
  exact ⟨a,b,ha,hb,e,lo,hi,by omega⟩

theorem lowerTwo (h : ¬hit n p) (odd : p%2=1) (x : live n p) : live n (p-2) := by
  obtain ⟨a,b,ha,hb,e,lo,hi,le⟩ := lower h x
  have ev := primeEven ha
  exact ⟨a,b,ha,hb,e,lo,hi,by omega⟩

theorem keeps (h : covers n p) (fail : ¬hit n p)
    (skip : q=p-1 ∨ (q=p-2 ∧ p%2=1)) : covers n q := by
  intro pair
  rcases skip with rfl|⟨rfl,odd⟩
  · exact lower fail (h pair)
  exact lowerTwo fail odd (h pair)

theorem uniqueCut (miss : ¬hit n p) (h : live n p) (fail : ¬live n (p-2)) :
    (p-1).Prime ∧ (n-(p-1)).Prime ∧ p%2=0 := by
  obtain ⟨a,b,ha,hb,e,lo,hi,le⟩ := lower miss h
  have huge : ¬a≤p-2 := fun y => fail ⟨a,b,ha,hb,e,lo,hi,y⟩
  have ev := primeEven ha
  rw [show p-1=a by omega,show n-a=b by omega]
  exact ⟨ha,hb,by omega⟩

end TM17.Cut
#print axioms TM17.Cut.coversFrom
#print axioms TM17.Cut.keeps
#print axioms TM17.Cut.uniqueCut
