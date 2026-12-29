import HistoryRead
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
/-! A control can now remember which of the 34 instructions led here,
even when two instructions have the same destination. A separate
startup of arbitrary duration is permitted. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace TM17.Next.History
open Touch
variable {k : ℕ} {M : Machine k} {f : Slot → Fin k}
variable {a : Config k} {offset : ℕ}

def Redirects (M : Machine k) (f : Slot → Fin k) (a : Config k) (offset : ℕ) : Prop :=
  ∀ t x y, run machine initial t=some x → step machine x=some y → ¬flag x → ¬flag y →
    run M a (offset+(t+1))=some (f (key x),y.2)

def send (f : Slot → Fin k) (p : Slot) : Move k := ((out p).1,(out p).2,f p)

def Fits (M : Machine k) (f : Slot → Fin k) : Prop :=
  ∀ p b, seen p b=true → act M (f p) b=some (send f (link p b))

theorem shape {x y : Config 17} (e : step machine x=some y) :
    paint x.2 (op (key x))=y := by
  change (act machine (key x).1 (key x).2).map (paint x.2)=some y at e
  rw [lookup,Option.map_some] at e
  exact Option.some.inj e

theorem followsKey {x y : Config 17} (e : step machine x=some y) :
    link (key x) (y.2 0)=key y := by rw [←shape e];rfl

theorem fits (h : Redirects M f a offset) : Fits M f := by
  intro p b hb
  obtain ⟨t,x,y,z,r,e,u,hp,hy,nx,ny,nz,asym⟩ := visits hb
  subst p
  subst b
  have r' : run machine initial (t+1)=some y := by rw [run_add,r];exact e
  have v := h (t+1) y z r' u ny nz
  rw [←Nat.add_assoc offset (t+1) 1,run_add,h t x y r e nx ny,Option.bind_some] at v
  change (act M (f (key x)) (y.2 0)).map (paint y.2)=some (f (key y),z.2) at v
  obtain ⟨m,hm,q⟩ := Option.map_eq_some_iff.mp v
  rw [hm,followsKey e]
  apply congrArg some
  apply uniqueMove _ asym
  rw [q,←shape u]
  rfl

def basis (j : Fin 17) : Slot :=
  match j with
  | 0 => (0,false)
  | 1 => (13,true)
  | 2 => (2,true)
  | 3 => (10,true)
  | 4 => (14,true)
  | 5 => (5,false)
  | 6 => (6,true)
  | 7 => (7,false)
  | 8 => (7,true)
  | 9 => (9,false)
  | 10 => (0,true)
  | 11 => (11,false)
  | 12 => (5,true)
  | 13 => (13,false)
  | 14 => (3,false)
  | 15 => (15,true)
  | _ => (9,true)

theorem basis_ok : ∀ j, dst (basis j)=j ∧ ∀ b, seen (basis j) b=true := by
  decide +kernel

theorem row (h : Fits M f) (j : Fin 17) (b : Bool) :
    act M (f (basis j)) b=some (send f (j,b)) := by
  rw [h _ _ ((basis_ok j).2 b)]
  unfold link
  rw [(basis_ok j).1]

theorem propagate (h : Fits M f) {p q : Slot} (e : f p=f q)
    (b : Bool) (hp : seen p b=true) (hq : seen q b=true) :
    out (link p b)=out (link q b) ∧ f (link p b)=f (link q b) := by
  have a := h p b hp
  rw [e,h q b hq] at a
  have v := (Option.some.inj a).symm
  exact ⟨congrArg (fun m : Move k => (m.1,m.2.1)) v,congrArg (fun m : Move k => m.2.2) v⟩

def agree : ℕ → Slot → Slot → Bool
  | 0,_,_ => true
  | n+1,p,q => decide (∀ b, seen p b=true → seen q b=true →
      out (link p b)=out (link q b) ∧ agree n (link p b) (link q b)=true)

theorem compatible (h : Fits M f) (n : ℕ) {p q : Slot} (e : f p=f q) :
    agree n p q=true := by
  induction n generalizing p q with
  | zero => rfl
  | succ n ih =>
    rw [agree,decide_eq_true_eq]
    intro b hp hq
    obtain ⟨i,j⟩ := propagate h e b hp hq
    exact ⟨i,ih j⟩

theorem separated : ∀ i j, agree 2 (basis i) (basis j)=true → i=j := by decide +kernel

theorem distinct (h : Fits M f) : Function.Injective (f ∘ basis) :=
  fun _ _ eq => separated _ _ (compatible h _ eq)

theorem minimum (h : Fits M f) : 17≤k := by
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ (distinct h)

theorem names (h : Fits M f) (le : k≤17) : Function.Bijective (f ∘ basis) := by
  have e : k=17 := le_antisymm le (minimum h)
  subst k
  exact ⟨distinct h,Finite.injective_iff_surjective.mp (distinct h)⟩

theorem noHalt (h : Redirects M f a offset) (le : k≤17) : ∀ x, step M x≠none := by
  rintro ⟨s,v⟩ dead
  have u := fits h
  obtain ⟨i,rfl⟩ := (names u le).2 s
  change (act M (f (basis i)) (v 0)).map (paint v)=none at dead
  rw [row u,Option.map_some] at dead
  contradiction

theorem options : ∀ (p : Slot) (i : Fin 17), agree 3 p (basis i)=true →
    i=dst p ∨ ((p=(3,true) ∨ p=(16,false)) ∧ i=3) ∨ (p=(12,false) ∧ i=13) := by
  decide +kernel

end TM17.Next.History
#print axioms TM17.Next.History.fits
#print axioms TM17.Next.History.minimum
#print axioms TM17.Next.History.noHalt
#print axioms TM17.Next.History.options
