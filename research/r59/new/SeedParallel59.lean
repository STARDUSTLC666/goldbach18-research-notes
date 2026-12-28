import SeedTransfer59
/-! A translated collision at the head gives common futures of two
finite families at every sufficiently large right extension. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Goldbach18.Seed59
open Twin33 Seed54 Cross49 Rise56
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q a b n t u : ℕ}
  {x y : Config k} {i j : ℤ}

def Shared (M : Machine k) (o : Fin k) (p q a b n t : ℕ) :=
  ∀ d : ℕ, ∃ y, run M (pair o p (q+d)) n=some y ∧
    run M (pair o a (b+d)) t=some y

theorem common (g : run M (stream o p) n=some y)
    (h : run M (stream o a) t=some y) :
    ∃ q b, 2 ≤ q ∧ 2 ≤ b ∧ Shared M o p q a b n t := by
  obtain ⟨i,l,u,P⟩ := transfer g
  obtain ⟨j,r,s,A⟩ := transfer h
  let D := 2*(n:ℤ)+2*t+p+a+6
  let q := (D+i-p-2).toNat
  let b := (D+j-a-2).toNat
  have e : (p:ℤ)+q+2-i=D := by unfold q D;omega
  have f : (a:ℤ)+b+2-j=D := by unfold b D;omega
  refine ⟨q,b,by unfold D at *;omega,by unfold D at *;omega,?_⟩
  intro d
  have left := P ((p:ℤ)+(q+d:ℕ)+2) (by unfold D at *;omega)
  have right := A ((a:ℤ)+(b+d:ℕ)+2) (by unfold D at *;omega)
  rw [finite,show (p:ℤ)+(q+d:ℕ)+2-i=D+d by omega] at left
  rw [finite,show (a:ℤ)+(b+d:ℕ)+2-j=D+d by omega] at right
  exact ⟨_,left,right⟩

lemma Shared.symm (w : Shared M o p q a b n t) : Shared M o a b p q t n := by
  intro d
  obtain ⟨_,s,h⟩ := w d
  exact ⟨_,h,s⟩

lemma Shared.equal_sum (w : Shared M o p q a b n t) (v : Valid M o z)
    (hp : 1 ≤ p) (hq : 2 ≤ q) (ha : 1 ≤ a) (hb : 2 ≤ b) : p+q=a+b := by
  let N := p+q+a+b
  obtain ⟨_,s,h⟩ := w N.factorial
  obtain ⟨_,l⟩ := terminal v (silence hq (show p+q ≤ N by unfold N;omega)) hp (by omega)
  obtain ⟨_,r⟩ := terminal v (silence hb (show a+b ≤ N by unfold N;omega)) ha (by omega)
  obtain ⟨_,_,f⟩ := after (v.stops _) l s
  obtain ⟨_,_,g⟩ := after (v.stops _) r h
  have := (same v f g).2
  omega

lemma Shared.skip (w : Shared M o p q a b n t) (v : Valid M o z)
    (hp : 1 ≤ p) (hq : 2 ≤ q) (ha : 1 ≤ a) (hb : 2 ≤ b)
    {r : ℕ} (lo : a < r) (hi : r ≤ p) (pr : r.Prime) : False := by
  have eq := w.equal_sum v hp hq ha hb
  obtain ⟨d,small,large⟩ := Seed54.cross lo hi pr eq
  obtain ⟨y,g,h⟩ := w d
  obtain ⟨_,e⟩ := terminal v small ha (by omega)
  obtain ⟨u,_,f⟩ := after (v.stops _) e h
  apply large
  apply must_quiet v hp (by omega) (n:=n+u)
  rw [run_add,g,show p+(q+d)=a+(b+d) by omega]
  exact f

end Goldbach18.Seed59
#print axioms Goldbach18.Seed59.Shared.equal_sum
#print axioms Goldbach18.Seed59.Shared.skip

