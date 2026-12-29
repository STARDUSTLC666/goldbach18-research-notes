import SoloParity
/-! Relative configurations. The failure oscillator retains a record of
the row that failed. Two different failing rows give disjoint cycles. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
namespace TM17.Solo.Port
variable {x y z : Config 17} {d e m n : ℕ}

def Visit (x y : Config 17) := ∃ t, run table x t=some y
def Meet (x y : Config 17) := ∃ i j, run table x i=run table y j

theorem total (s : Fin 17) (b : Bool) : (act table s b).isSome := by
  revert s b
  decide +kernel

theorem alive (x : Config 17) (t : ℕ) : ∃ y, run table x t=some y := by
  induction t with
  | zero => exact ⟨x,rfl⟩
  | succ t ih =>
    obtain ⟨u,h⟩ := ih
    change ∃ y, (run table x t).bind (step table)=some y
    rw [h,Option.bind_some]
    obtain ⟨_,g⟩ := Option.isSome_iff_exists.mp (total u.1 (u.2 0))
    unfold act at g
    unfold step
    dsimp only
    rw [g]
    exact ⟨_,rfl⟩

theorem meetIff : Meet x y ↔ ∃ z, Visit x z ∧ Visit y z := by
  constructor
  · rintro ⟨i,j,h⟩
    obtain ⟨z,g⟩ := alive y j
    exact ⟨z,⟨i,h.trans g⟩,j,g⟩
  rintro ⟨_,⟨i,h⟩,j,g⟩
  exact ⟨i,j,h.trans g.symm⟩

theorem Visit.trans (h : Visit x y) (g : Visit y z) : Visit x z := by
  obtain ⟨i,a⟩ := h
  obtain ⟨j,b⟩ := g
  exact ⟨i+j,by rw [run_add,a,Option.bind_some,b]⟩

theorem Meet.symm (h : Meet x y) : Meet y x := by
  obtain ⟨i,j,a⟩ := h
  exact ⟨j,i,a.symm⟩

theorem Meet.advance (h : Meet x y) (v : Visit x z) : Meet z y := by
  obtain ⟨i,j,a⟩ := h
  obtain ⟨t,b⟩ := v
  refine ⟨i,j+t,?_⟩
  rw [run_add table y j,←a,←run_add,Nat.add_comm i t,run_add,b,Option.bind_some]

def flag (n : ℕ) := view (point 1 (n-1) [] [])
theorem cycle (n : ℕ) : run table (flag n) 2=some (flag n) := by
  exact iterate_sound (loopOne [false] (one (n-1) [false]))

theorem atEven (n k : ℕ) : run table (flag n) (2*k)=some (flag n) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,run_add,ih,Option.bind_some,cycle]

theorem stripe (n i : ℕ) : (flag n).2 (.ofNat (i+2))=true ↔ i<n-1 := by
  change (one (n-1) [false])[i]?.getD false=true ↔ _
  rw [read_rep]
  have h := allZero_zero 1 allZero_nil (i-(n-1))
  change [false][i-(n-1)]?.getD false=false at h
  rw [h]
  simp

theorem distinct (lo : 1≤n) (lt : n<m) : ¬ Meet (flag n) (flag m) := by
  rintro ⟨i,j,h⟩
  have a : run table (flag n) (i+j)=some (flag m) := by
    rw [run_add,h,←run_add,←two_mul,atEven]
  let k := (i+j)/2
  rcases (by unfold k;omega : i+j=2*k ∨ i+j=2*k+1) with eq|eq
  · rw [eq,atEven] at a
    have s := (stripe m (n-1)).mpr (by omega)
    rw [←Option.some.inj a,stripe] at s
    omega
  rw [eq,run_add,atEven,Option.bind_some] at a
  have r : (1:Fin 17)=12 := congrArg Prod.fst (Option.some.inj a)
  contradiction

theorem rowAt (hd : 2≤d) (even : 2∣d) (k : ℕ)
    (prev : ∀ j<k, Gold (d+4+2*j)) : Visit (seedAt d) (row (d+4+2*k)) := by
  induction k with
  | zero => exact ⟨_,launchAt hd even⟩
  | succ k ih =>
    have g := (advance (by omega : 6≤d+4+2*k) (by omega) (prev k (by omega)) [] []).reaches
    rw [padding] at g
    obtain ⟨t,_,h⟩ := g
    rw [show d+4+2*(k+1)=d+4+2*k+2 by omega]
    exact (ih (fun i h => prev i (by omega))).trans ⟨t,h⟩

theorem repeatBound (hd : 2≤d) (even : 2∣d) {i j : ℕ} (lt : i<j)
    (h : run table (seedAt d) i=run table (seedAt d) j) :
    ∃ n, bad n ∧ d+4≤n ∧ n≤d+2*j+2 := by
  by_contra no
  have prev (u : ℕ) (hu : u<j) : Gold (d+4+2*u) := by
    by_contra miss
    exact no ⟨d+4+2*u,⟨by omega,by omega,miss⟩,by omega,by omega⟩
  obtain ⟨_,g⟩ := rowAt hd even j prev
  obtain ⟨_,_,a,b,w⟩ := span (d+4+2*j) (by omega)
  have := Repeat.speed (supportAt d) lt h g a b
  omega

theorem firstSignal (hd : 2≤d) (even : 2∣d) (b : bad m) (lo : d+4≤m) :
    ∃ n, d+4≤n ∧ n≤m ∧ bad n ∧ Visit (seedAt d) (flag n) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases earlier : ∃ v, v<m ∧ bad v ∧ d+4≤v
    · obtain ⟨v,lt,bv,lv⟩ := earlier
      obtain ⟨n,h,l,g,t⟩ := ih v lt bv lv
      exact ⟨n,h,by omega,g,t⟩
    have em := b.2.1
    let k := (m-(d+4))/2
    have eq : d+4+2*k=m := by unfold k;omega
    have prev (j : ℕ) (hj : j<k) : Gold (d+4+2*j) := by
      by_contra miss
      exact earlier ⟨d+4+2*j,by omega,⟨by omega,by omega,miss⟩,by omega⟩
    have a := rowAt hd even k prev
    rw [eq] at a
    obtain ⟨p,best,ok,t,f⟩ := search (by omega : 6≤m) em [] []
    have small := mt ok.mpr b.2.2
    have pos := best.1
    rw [show p=1 by omega] at f
    exact ⟨m,lo,le_rfl,b,a.trans ⟨t,iterate_sound f⟩⟩

theorem collision (h : Meet (flag n) y) :
    ∃ i, run table y i=run table y (i+2) := by
  obtain ⟨i,j,h⟩ := h
  refine ⟨j,?_⟩
  rw [run_add table y j,←h,←run_add,Nat.add_comm i 2,run_add,cycle,Option.bind_some]

theorem injective (hd : 2≤d) (even : 2∣d) :
    Function.Injective (run table (seedAt d)) ↔ ∀ n, d+4≤n → 2∣n → Gold n := by
  constructor
  · intro inj n le en
    by_contra miss
    obtain ⟨m,_,_,_,t,h⟩ := firstSignal hd even (m:=n) ⟨by omega,en,miss⟩ le
    obtain ⟨i,g⟩ := collision (show Meet (flag m) (seedAt d) from ⟨0,t,h.symm⟩)
    have := inj g
    omega
  intro all i j g
  rcases lt_trichotomy i j with lt|eq|gt
  · obtain ⟨n,b,lo,_⟩ := repeatBound hd even lt g
    exact (b.2.2 (all n lo b.2.1)).elim
  · exact eq
  obtain ⟨n,b,lo,_⟩ := repeatBound hd even gt g.symm
  exact (b.2.2 (all n lo b.2.1)).elim

theorem interval (hd : 2≤d) (le : d≤e) (ed : 2∣d) (ee : 2∣e) :
    Meet (seedAt d) (seedAt e) ↔ ∀ n, d+4≤n → n<e+4 → 2∣n → Gold n := by
  constructor
  · intro g n lo hi even
    by_contra miss
    obtain ⟨a,la,ha,_,va⟩ := firstSignal hd ed (m:=n) ⟨by omega,even,miss⟩ lo
    have meet := g.advance va
    obtain ⟨i,h⟩ := collision meet
    have he : 2≤e := by omega
    obtain ⟨p,b,lp,_⟩ := repeatBound he ee (by omega : i<i+2) h
    obtain ⟨m,lm,_,_,v⟩ := firstSignal he ee b lp
    exact distinct (by omega : 1≤a) (by omega : a<m) (meet.symm.advance v).symm
  intro all
  let k := (e-d)/2
  have eq : d+4+2*k=e+4 := by unfold k;omega
  obtain ⟨t,h⟩ := rowAt hd ed k (fun j hj => all _ (by omega) (by omega) (by omega))
  rw [eq] at h
  exact ⟨t,_,h.trans (launchAt (by omega : 2≤e) ee).symm⟩

theorem single (hn : 6≤n) (even : 2∣n) :
    (∃ x, Visit (seedAt (n-4)) x ∧ Visit (seedAt (n-2)) x) ↔ Gold n := by
  rw [←meetIff,interval (by omega) (by omega) (by omega) (by omega)]
  constructor
  · exact fun h => h n (by omega) (by omega) even
  intro h v lo hi ev
  rwa [show v=n by omega]

end TM17.Solo.Port
#print axioms TM17.Solo.Port.distinct
#print axioms TM17.Solo.Port.repeatBound
#print axioms TM17.Solo.Port.injective
#print axioms TM17.Solo.Port.interval
#print axioms TM17.Solo.Port.single
