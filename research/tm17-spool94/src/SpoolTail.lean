import SpoolSeed
/-! A successful row starts another on its right. If the first right
prime is q>2, the new sum is q+1. It is at most half plus one. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
namespace TM17.Spool
variable {n p q t : ℕ}

def Safe (n : ℕ) := ∀ k : ℕ, 4≤k → 2∣k → k≤n → Has k

theorem branch (hn : 4<n) (ev : 2∣n) (yes : Has n) (l : Bits) :
    ∃ a b t, First (n-2) 2 a b ∧ 4≤b+1 ∧ 2∣b+1 ∧ 2*b≤n ∧
      run table (row n l) (t+9)=some (row (b+1) (back a l)) := by
  rcases full (by omega : 4≤n) l [] with ⟨_,a,b,t,h,g⟩|⟨bad,_⟩
  · have ha := h.primes.1
    have hb := h.primes.2
    have ex := ha.eq_two_or_odd
    have ey := hb.eq_two_or_odd
    have sm := h.sum
    have la := ha.two_le
    have lb := hb.two_le
    have order : b≤a := h.maximal b a hb ha (by omega) (by omega)
    refine ⟨a,b,t,h,by omega,by omega,by omega,?_⟩
    rw [row,run_add,iterate_sound g]
    exact push (p:=b) (by omega) (back a l)
  exact (bad yes).elim

def extend (l : Bits) := back 3 (back 2 l)
theorem stitch (l : Bits) :
    run table (row 4 l) 311=some (row 4 (extend l)) := by
  have a := accepted (p:=2) (by decide) (q:=2) (by decide) l []
  have b := (drain 2 (back 2 l) []).plus
    (singletonPrime (p:=5) (by decide) (back 2 l) [])
  have c := (badLeft (p:=4) (by decide) (by decide) 2 (back 2 l) []).plus
    (accepted (p:=3) (by decide) (q:=3) (by decide) (back 2 l) [])
  have s₁ : run table (row 4 l) 28=some (view (lip 2 (back 2 l) [])) :=
    iterate_sound (a.time (by decide +kernel))
  have s₂ : run table (view (pair 1 2 (back 2 l) [])) 134=
      some (view (lip 5 (back 2 l) [])) := iterate_sound (b.time (by decide +kernel))
  have s₃ : run table (row 6 (back 2 l)) 122=some (view (lip 3 (extend l) [])) :=
    iterate_sound (c.time (by decide +kernel))
  have combine {a b c : Config 17} {j k : ℕ}
      (u : run table a j=some b) (v : run table b k=some c) :
      run table a (j+k)=some c := by rw [run_add,u];exact v
  have first := combine s₁ (push (p:=2) (by omega) (back 2 l))
  have next := combine (combine first s₂) (push (p:=5) (by omega) (back 2 l))
  exact combine (combine next s₃) (push (p:=3) (by omega) (extend l))

theorem descend (hn : 4≤n) (ev : 2∣n) (safe : Safe n) (l : Bits) :
    ∃ t u, run table (row n l) t=some (row 4 u) := by
  induction n using Nat.strong_induction_on generalizing l with
  | ind n ih =>
    by_cases eq : n=4
    · exact ⟨0,l,by rw [eq];rfl⟩
    obtain ⟨a,b,t,_,hb,be,le,g⟩ := branch (by omega : 4<n) ev (safe n hn ev le_rfl) l
    obtain ⟨v,u,k⟩ := ih (b+1) (by omega) hb be
      (fun j s e k => safe j s e (by omega)) (back a l)
    exact ⟨t+9+v,u,by rw [run_add,g];exact k⟩

theorem repeatTail (i : ℕ) (l : Bits) :
    ∃ u, run table (row 4 l) (311*i)=some (row 4 u) ∧ u.length=l.length+9*i := by
  induction i with
  | zero => exact ⟨l,rfl,by omega⟩
  | succ i ih =>
    obtain ⟨u,g,sz⟩ := ih
    have ext : (extend u).length=u.length+9 := by
      change u.length+9=u.length+9
      rfl
    refine ⟨extend u,?_,by omega⟩
    rw [Nat.mul_succ,run_add,g]
    exact stitch u

end TM17.Spool
#print axioms TM17.Spool.branch
#print axioms TM17.Spool.descend
#print axioms TM17.Spool.stitch
#print axioms TM17.Spool.repeatTail
