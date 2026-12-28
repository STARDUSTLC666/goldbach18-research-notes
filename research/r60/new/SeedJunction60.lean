import SeedAlign60
/-! Within the whole gapped family every positive-time predecessor
is unique. Adding the pure ray permits at most one joining vertex. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Goldbach18.Seed60
open Twin33 Seed54 Cross49 Rise56 Seed59 Unit50
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q a b n t u : ℕ}
  {x y : Config k} {i j : ℤ}


variable {w : Config k}

def Gapped (M : Machine k) (o : Fin k) (w : Config k) : Prop :=
  ∃ p n, 1 ≤ p ∧ run M (stream o p) n=some w

def OnRay (M : Machine k) (o : Fin k) (w : Config k) : Prop :=
  ∃ n, run M (ray o) n=some w

def Either (M : Machine k) (o : Fin k) (w : Config k) :=
  Gapped M o w ∨ OnRay M o w

def Fork (M : Machine k) (o : Fin k) (w : Config k) :=
  ∃ x y, Either M o x ∧ Either M o y ∧ step M x=some w ∧ step M y=some w ∧ x≠y

lemma succ_run (h : run M x n=some y) (e : step M y=some w) :
    run M x (n+1)=some w := by
  change (run M x n).bind _ = _
  rw [h]
  exact e

theorem Gapped.previous (v : Valid M o z) (hx : Gapped M o x) (hy : Gapped M o y)
    (ex : step M x=some w) (ey : step M y=some w) : x=y := by
  obtain ⟨_,_,hp,g⟩ := hx
  obtain ⟨_,_,ha,h⟩ := hy
  have k := rewind v hp ha (succ_run g ex) (succ_run h ey)
  exact Option.some.inj (g.symm.trans (k.trans h))

theorem OnRay.previous (v : Valid M o z) (hx : OnRay M o x) (hy : OnRay M o y)
    (ex : step M x=some w) (ey : step M y=some w) : x=y := by
  obtain ⟨_,g⟩ := hx
  obtain ⟨_,h⟩ := hy
  have e := Nat.succ.inj (ray_injective v ((succ_run g ex).trans (succ_run h ey).symm))
  rw [e] at g
  exact Option.some.inj (g.symm.trans h)

lemma Gapped.future (hx : Gapped M o x) (e : run M x n=some y) : Gapped M o y := by
  obtain ⟨p,t,hp,g⟩ := hx
  exact ⟨p,t+n,hp,by rw [run_add,g];exact e⟩

lemma Fork.place (v : Valid M o z) (f : Fork M o w) :
    ∃ n x, run M (ray o) n=some x ∧ step M x=some w ∧
      ¬ Gapped M o x ∧ Gapped M o w := by
  obtain ⟨x,y,hx,hy,ex,ey,ne⟩ := f
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · exact (ne (Gapped.previous v hx hy ex ey)).elim
  · obtain ⟨n,g⟩ := hy
    exact ⟨n,y,g,ey,fun u => ne (Gapped.previous v hx u ex ey),hx.future (n:=1) ex⟩
  · obtain ⟨n,g⟩ := hx
    exact ⟨n,x,g,ex,fun u => ne (Gapped.previous v u hy ex ey),hy.future (n:=1) ey⟩
  exact (ne (OnRay.previous v hx hy ex ey)).elim

lemma position (hx : Gapped M o x) (hy : ¬Gapped M o y)
    (g : run M (ray o) (n+1)=some x) (h : run M (ray o) t=some y) : t ≤ n := by
  by_contra! gt
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le gt
  rw [run_add,g] at h
  exact hy (hx.future (n:=l) h)

theorem unique_fork (v : Valid M o z) (a : Fork M o x) (b : Fork M o y) : x=y := by
  obtain ⟨n,u,g,e,no,yes⟩ := a.place v
  obtain ⟨t,l,h,f,off,on⟩ := b.place v
  have r := succ_run g e
  have s := succ_run h f
  have := position yes off r h
  have := position on no s g
  rw [show n=t by omega] at r
  exact Option.some.inj (r.symm.trans s)

end Goldbach18.Seed60
#print axioms Goldbach18.Seed60.Gapped.previous
#print axioms Goldbach18.Seed60.unique_fork
