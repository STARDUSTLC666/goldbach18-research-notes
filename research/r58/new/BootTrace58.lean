import BootGuard58
/-! From a real execution to a count of distinct erased positions.
The coordinates here are absolute. Initially the head is at zero. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Goldbach18.Strip58
open Seed55 Cross49 Finset
variable {k n p q a b r : ℕ} {M : Machine k} {o z : Fin k} {l h : ℤ}
  {x y : A k} {f : ℕ → A k}

structure Trace (M : Machine k) (o : Fin k) (p q a b n : ℕ) (f : ℕ → A k) : Prop where
  start : (f 0).p=0
  src : Seed55.view (f 0)=pair o p q
  dst : Seed55.view (f n)=pair o a b
  path : ∀ i, i < n → Rel M (f i) (f (i+1))

lemma history {L : Logs k} (g : Walk M x y n L) :
    ∃ f : ℕ → A k, f 0=x ∧ f n=y ∧ ∀ i, i < n → Rel M (f i) (f (i+1)) := by
  induction g with
  | stop => exact ⟨fun _ => _,rfl,rfl,by simp⟩
  | @next x u y n _ e _ ih =>
    obtain ⟨v,z,t,h⟩ := ih
    let w : ℕ → A k
      | 0 => x
      | i+1 => v i
    refine ⟨w,rfl,t,?_⟩
    intro i a
    cases i with
    | zero => exact (show Rel M x (v 0) by rwa [z])
    | succ j => exact h j (by omega)

theorem record (g : run M (pair o p q) n=some (pair o a b)) :
    ∃ f, Trace M o p q a b n f := by
  let x : A k := ⟨o,0,(pair o p q).2⟩
  have h : Seed55.view x=pair o p q := by simp [Seed55.view,x,pair]
  rw [←h] at g
  obtain ⟨y,L,w,t⟩ := realize g
  obtain ⟨f,u,v,r⟩ := history w
  exact ⟨f,by rw [u],by rwa [u],by rwa [v],r⟩

def erase (f : ℕ → A k) (i : ℕ) : Prop :=
  (f i).tape (f i).p=true ∧ (f (i+1)).tape (f i).p=false

instance (i : ℕ) : Decidable (erase f i) := by unfold erase;infer_instance

lemma still (w : ∀ i, i < n → Rel M (f i) (f (i+1)))
    (start : Solid l h (f 0).tape)
    (none : ∀ i, i < n → l ≤ (f i).p → (f i).p ≤ h → ¬erase f i) :
    Dry M l h (f 0) (f n) n := by
  induction n generalizing f with
  | zero => exact .stop start
  | succ n ih =>
    have e := w 0 (by omega)
    refine .next start e (ih (f:=fun j => f (j+1)) (fun i t => w (i+1) (by omega)) ?_
      (fun i t => none (i+1) (by omega)))
    intro j a b
    change (f 1).tape j=true
    by_cases g : j=(f 0).p
    · subst j
      cases u : (f 1).tape (f 0).p with
      | true => rfl
      | false => exact (none 0 (by omega) a b ⟨start _ a b,u⟩).elim
    obtain ⟨_,_,_,_,d⟩ := e
    rw [d,ite_eq_right g]
    exact start j a b

def Required (k p q a b : ℕ) : Prop :=
    p+q < a+b ∨ (p+q=a+b ∧ ∃ r, a < r ∧ r ≤ p ∧ r.Prime ∧ k < (p+q-r).minFac)

theorem window (valid : Valid M o z)
    (hp : 1 ≤ p) (hq : 2 ≤ q) (ha : 1 ≤ a) (hb : 2 ≤ b)
    (shape : Required k p q a b)
    (w : Trace M o p q a b n f)
    (lo : (p:ℤ)+2 ≤ l) (hi : l+k ≤ (p:ℤ)+q+2) :
    ∃ i, i < n ∧ l ≤ (f i).p ∧ (f i).p ≤ l+k ∧ erase f i := by
  by_contra! none
  have clean : Solid l (l+k) (f 0).tape := by
    intro j u v
    rw [contents w.src,w.start,decide_eq_true_eq]
    omega
  have g := still w.path clean none
  rcases shape with rise|⟨sum,s,lower,upper,pr,rough⟩
  · exact mustWriteRise valid hp hq ha hb rise w.src w.dst
      (by rw [w.start];omega) (by rw [w.start];omega) le_rfl g
  exact mustWriteDrop valid hp hq ha hb sum lower upper pr rough w.src w.dst
    (by rw [w.start];omega) (by rw [w.start];omega) le_rfl g

/-- Count physical coordinates, discarding repeated erasures of the
same cell. Positions outside the original second block are ignored. -/
def erased (f : ℕ → A k) (p q n : ℕ) : Finset ℤ :=
  ((range n).filter (fun i => (p:ℤ)+2 ≤ (f i).p ∧ (f i).p ≤ (p:ℤ)+q+2 ∧ erase f i)).image
    (fun i => (f i).p)

theorem density (valid : Valid M o z)
    (hp : 1 ≤ p) (hq : 2 ≤ q) (ha : 1 ≤ a) (hb : 2 ≤ b)
    (shape : Required k p q a b)
    (w : Trace M o p q a b n f) :
    (q+1)/(k+1) ≤ (erased f p q n).card := by
  let m := (q+1)/(k+1)
  let base (i : Fin m) : ℤ := (p:ℤ)+2+↑(i.val*(k+1))
  have endAt (i : Fin m) : base i+k ≤ (p:ℤ)+q+2 := by
    have u : (i.val+1)*(k+1) ≤ q+1 :=
      (Nat.mul_le_mul_right _ i.isLt).trans (Nat.div_mul_le_self _ _)
    rw [Nat.succ_mul] at u
    unfold base
    omega
  have point (i : Fin m) : ∃ t, t < n ∧ base i ≤ (f t).p ∧
      (f t).p ≤ base i+k ∧ erase f t :=
    window valid hp hq ha hb shape w (by unfold base;omega) (endAt i)
  choose t ht using point
  let g (i : Fin m) := (f (t i)).p
  have strict : StrictMono g := by
    intro i j ij
    have u : (i.val+1)*(k+1) ≤ j.val*(k+1) := Nat.mul_le_mul_right _ ij
    rw [Nat.succ_mul] at u
    have v := (ht i).2.2.1
    have r := (ht j).2.1
    unfold g
    unfold base at v r
    omega
  have sub : univ.image g ⊆ erased f p q n := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨v,s,h,e⟩ := ht i
    have z := endAt i
    exact mem_image.mpr ⟨t i,mem_filter.mpr ⟨mem_range.mpr v,
      by unfold base at s;omega,h.trans z,e⟩,rfl⟩
  have bound := card_le_card sub
  rwa [card_image_of_injective _ strict.injective,card_univ,Fintype.card_fin] at bound
end Goldbach18.Strip58
#print axioms Goldbach18.Strip58.record
#print axioms Goldbach18.Strip58.window
#print axioms Goldbach18.Strip58.density
