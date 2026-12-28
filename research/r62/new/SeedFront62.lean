import SeedBand62
/-! At the first visit to a potential separator the two tapes differ
only at the current bit. All timing is relative to that visit. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 9000
namespace Goldbach18.Seed62
open Twin33 Seed54 Cross49 Rise56 Seed59 Unit50 Seed60
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q a b n t u : ℕ}
  {x y : Config k} {i j : ℤ}
variable {s : Fin k}

def punch (x : Config k) (i : ℤ) : Config k :=
  (x.1,fun j => if j=i then false else x.2 j)

theorem punch_ray (o : Fin k) (p : ℕ) : punch (ray o) (p+1)=stream o p := by
  refine Prod.ext rfl ?_
  funext j
  simp only [punch,ray,stream]
  split
  · exact (decide_eq_false (by omega)).symm
  simp only [decide_eq_decide]
  omega

lemma move_punch (x : Config k) (i d : ℤ) (pos : 0 < i) (v : Bool) (s : Fin k) :
    move (punch x i) v d s = punch (move x v d s) (i-d) := by
  refine Prod.ext rfl ?_
  funext j
  simp only [move,punch]
  split_ifs <;> first | rfl | omega

lemma visit_punch (g : Visit M x i n y) : Visit M (punch x i) i n (punch y 0) := by
  induction g with
  | atCell => exact .atCell _
  | @before x y i v d s t pos e u ih =>
    apply Visit.before pos (w:=v) (r:=d) (s:=s)
    · simpa only [Twin33.read,punch,ite_eq_right (show 0≠i by omega)] using e
    rw [move_punch x i (dir d) pos]
    exact ih

def Front (M : Machine k) (o : Fin k) (p : ℕ) (s : Fin k) :=
  ∃ n x, Visit M (ray o) ((p:ℤ)+1) n x ∧ x.1=s

def Fresh (x : Config k) := ∀ j : ℤ, 0 ≤ j → x.2 j=true

theorem both (g : Visit M (ray o) (p+1) n x) :
    Fresh x ∧ run M (stream o p) n=some (punch x 0) := by
  constructor
  · intro t ht
    rw [g.side t ht]
    exact decide_eq_true (by omega)
  rw [←punch_ray]
  exact (visit_punch g).run_eq

theorem present (v : Valid M o z) (p : ℕ) : ∃ s, Front M o p s := by
  obtain ⟨n,x,g⟩ := escape v (.inl rfl) (n:=0) rfl ((p:ℤ)+1) (by omega)
  exact ⟨_,n,x,g,rfl⟩

theorem visible (v : Valid M o z) {start : Config k} (source : Source o start)
    (g : run M start n=some x) : Twin33.read M x ≠ none := by
  intro h
  obtain ⟨w,u⟩ := live v source (n+1)
  change (run M start n).bind _=some w at u
  rw [g] at u
  have no : step M x=none := Option.map_eq_none_iff.mpr h
  exact (show (none : Option (Config k)) ≠ some w by simp) (no.symm.trans u)

theorem active (v : Valid M o z) (h : Front M o p s) (l : 2 ≤ p) :
    act M s true≠none ∧ act M s false≠none ∧ s≠z := by
  obtain ⟨n,x,g,rfl⟩ := h
  obtain ⟨f,u⟩ := both g
  have high : act M x.1 true≠none := by
    rw [←f 0 le_rfl]
    exact visible v (.inl rfl) g.run_eq
  have low : act M x.1 false≠none := visible v (.inr ⟨p,l,rfl⟩) u
  exact ⟨high,low,fun e => low (by rw [e,v.halt])⟩

def Merge (M : Machine k) (s : Fin k) (d : ℤ) :=
  ∀ x : Config k, x.1=s → Fresh x →
    ∃ n t y, run M x n=some y ∧ run M (punch x 0) t=some y ∧ (t:ℤ)-n=d

theorem merged (h : Front M o p s) (u : Merge M s i) : Lock M o p i := by
  obtain ⟨n,x,g,e⟩ := h
  obtain ⟨f,a⟩ := both g
  obtain ⟨r,t,y,b,c,d⟩ := u x e f
  exact ⟨n+r,n+t,y,by rw [run_add,g.run_eq];exact b,by rw [run_add,a];exact c,by omega⟩

theorem once (v : Valid M o z) (h : Front M o p s) (u : Front M o q s)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (l : Merge M s i) : p=q :=
  unique v (merged h l) (merged u l) hp hq

end Goldbach18.Seed62
#print axioms Goldbach18.Seed62.both
#print axioms Goldbach18.Seed62.present
#print axioms Goldbach18.Seed62.active
#print axioms Goldbach18.Seed62.merged
#print axioms Goldbach18.Seed62.once
