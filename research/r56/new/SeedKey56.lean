import SeedOuter56
/-! A coloring of the input boundaries plus three extra classes
suffices to distinguish all duplicate crossing words. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Goldbach18.Seed56
open Cross49 Seed55 Finset
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q a b n r : ℕ}

def slot (c : Zone) (r : ℕ) : ℕ :=
  match c with
  | .before => 0
  | .front => 1
  | .beyond => 2
  | .back => r+3

theorem slot_eq {c c' : Zone} {u v : ℕ} (e : slot c u=slot c' v) :
    c=c' ∧ (c=.back → u=v) := by
  cases c <;> cases c' <;> simp [slot] at e ⊢ ; omega

structure Keys (k R q n : ℕ) where
  S : Finset ℤ
  L : Logs k
  C : ℤ → ℕ
  size : S.card=q
  charge : (∑ i ∈ S, (L i).length) ≤ n
  bound : ∀ i∈S, C i<R
  distinguish : ∀ i∈S, ∀ j∈S, C i=C j → L i=L j → i=j

theorem color (v : Valid M o z) (hp : 1≤p) (hq : 2≤q)
    (hb : 2≤b) (sum : p+q=a+b)
    (g : run M (pair o p q) n=some (pair o a b))
    (key : ℕ → ℕ) {R : ℕ} (bound : ∀ i, i < q → key i<R)
    (avoid : ∀ i j, i < j → j < q → key i=key j → ¬ Family M o p q a b (j-i)) :
    Nonempty (Keys k (R+3) q n) := by
  let x : A k := ⟨o,0,(pair o p q).2⟩
  have inp : Seed55.view x=pair o p q := by simp [x,Seed55.view,pair]
  rw [←inp] at g
  obtain ⟨y,L,w,u⟩ := realize g
  let S := Ico ((p:ℤ)+2) ((p:ℤ)+q+2)
  let C (i : ℤ) := slot (region y a b i) (key (i-p-2).toNat)
  have near (i : ℤ) (hi : i∈S) (j : ℤ) (hj : j∈S) (e : C i=C j)
      (e' : L i=L j) : j ≤ i := by
    by_contra! lt
    obtain ⟨li,ui⟩ := mem_Ico.mp hi
    obtain ⟨lj,uj⟩ := mem_Ico.mp hj
    obtain ⟨shape,same⟩ := slot_eq e
    have H : Record M o p q a b (region y a b i) i j :=
      ⟨x,y,n,L,w,rfl,inp,u,e',same_region shape⟩
    obtain ⟨back',fam⟩ := H.family v hp hq hb sum li lt (by omega)
    apply avoid (i-p-2).toNat (j-p-2).toNat (by omega) (by omega) (same back')
    rwa [show (j-p-2).toNat-(i-p-2).toNat=(j-i).toNat by omega]
  refine ⟨⟨S,L,C,?_,w.cost S,?_,?_⟩⟩
  · simp only [S,Int.card_Ico]
    omega
  · intro i hi
    obtain ⟨l,u⟩ := mem_Ico.mp hi
    have := bound (i-p-2).toNat (by omega)
    unfold C
    cases region y a b i <;> simp only [slot] <;> omega
  intro i hi j hj e eq
  exact (near j hj i hi e.symm eq.symm).antisymm (near i hi j hj e eq)

theorem grouped (v : Valid M o z) (hp : 1≤p) (hq : 2≤q) (hb : 2≤b)
    (sum : p+q=a+b) (g : run M (pair o p q) n=some (pair o a b))
    (hr : 0<r) (avoid : ∀ d, 0<d → d<r → ¬ Family M o p q a b d) :
    Nonempty (Keys k (q/r+4) q n) := by
  apply color v hp hq hb sum g (fun i => i/r) (R:=q/r+1)
  · intro i hi
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hi.le)
  intro i j lt _ same
  apply avoid (j-i) (by omega)
  have hi := Nat.div_add_mod i r
  have hj := Nat.div_add_mod j r
  rw [same] at hi
  have := Nat.mod_lt j hr
  omega

end Goldbach18.Seed56
#print axioms Goldbach18.Seed56.color
#print axioms Goldbach18.Seed56.grouped
