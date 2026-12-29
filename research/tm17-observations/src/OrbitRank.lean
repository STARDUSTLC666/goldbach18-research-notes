import Tape68
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
/-! Group observations by the scanned bit, written bit and direction.
No internal state labels are prescribed. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace TM17.Next.Orbit
variable {k : ℕ} {M : Machine k}
def input (g : ℕ) := decide (4 ≤ g)
def write (g : ℕ) := decide (2 ≤ g%4)
def dir (g : ℕ) := decide (g%2=1)
def output (M : Machine k) (s : Fin k) (b : Bool) :=
  (act M s b).map (fun w => (w.1,w.2.1))
def bucket (M : Machine k) (g : ℕ) :=
  Finset.univ.filter (fun s => output M s (input g) = some (write g,dir g))
def size (M : Machine k) (g : ℕ) := (bucket M g).card

theorem apartOutput {a b : ℕ} (ha : a<8) (hb : b<8)
    (h : a≠b) (he : input a=input b) : (write a,dir a)≠(write b,dir b) := by
  have e : ∀ x y : Fin 8, x.val ≠ y.val → input x.val=input y.val →
      (write x.val,dir x.val)≠(write y.val,dir y.val) := by decide +kernel
  exact e ⟨a,ha⟩ ⟨b,hb⟩ h he

def block (M : Machine k) (b : ℕ) :=
  (bucket M b ∪ bucket M (b+1)) ∪ (bucket M (b+2) ∪ bucket M (b+3))

theorem bound {b : ℕ} (hb : b=0 ∨ b=4) (M : Machine k) :
    (block M b).card = size M b + size M (b+1) + size M (b+2) + size M (b+3) := by
  have d (i j : ℕ) (hi : b≤i) (hj : j≤b+3) (lt : i<j) :
      Disjoint (bucket M i) (bucket M j) := by
    have e : input i=input j := by unfold input;rw [decide_eq_decide];omega
    refine Finset.disjoint_left.mpr ?_
    intro s a c
    have u := (Finset.mem_filter.mp a).2
    have v := (Finset.mem_filter.mp c).2
    rw [e] at u
    exact apartOutput (by omega) (by omega) (ne_of_lt lt) e (Option.some.inj (u.symm.trans v))
  have h : Disjoint (bucket M b ∪ bucket M (b+1)) (bucket M (b+2) ∪ bucket M (b+3)) := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
    exact ⟨⟨d _ _ (by omega) (by omega) (by omega),d _ _ (by omega) (by omega) (by omega)⟩,
      ⟨d _ _ (by omega) (by omega) (by omega),d _ _ (by omega) (by omega) (by omega)⟩⟩
  unfold block size
  rw [Finset.card_union_of_disjoint h,Finset.card_union_of_disjoint
      (d b (b+1) (by omega) (by omega) (by omega)),
      Finset.card_union_of_disjoint (d (b+2) (b+3) (by omega) (by omega) (by omega))]
  omega

theorem cap {b : ℕ} (hb : b=0 ∨ b=4) (M : Machine k) :
    size M b + size M (b+1) + size M (b+2) + size M (b+3) ≤ k := by
  rw [←bound hb M]
  simpa only [Fintype.card_fin] using (Finset.card_le_univ (block M b))

structure Atlas (M : Machine k) (q : ℕ → Fin k) (t : ℕ → ℕ) : Prop where
  read : ∀ i, t i<8 →
    act M (q i) (input (t i)) = some (write (t i),dir (t i),q (i+1))

def Avoid (q : ℕ → Fin k) (i : ℕ) : List ℕ → Prop
  | [] => True
  | j::l => q i≠q j ∧ Avoid q i l
def Clique (q : ℕ → Fin k) : List ℕ → Prop
  | [] => True
  | i::l => Avoid q i l ∧ Clique q l

variable {t : ℕ → ℕ} {q : ℕ → Fin k}
theorem avoid {i : ℕ} {l : List ℕ} (a : Avoid q i l) : q i ∉ l.map q := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [Avoid] at a
    exact fun h => (List.mem_cons.mp h).elim a.1 (ih a.2)
theorem distinct {l : List ℕ} (a : Clique q l) : (l.map q).Nodup := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [Clique] at a
    exact List.nodup_cons.mpr ⟨avoid a.1,ih a.2⟩

namespace Atlas
variable (h : Atlas M q t)
include h

theorem diff (i j : ℕ)
    (a : decide (t i<8 ∧ t j<8 ∧ input (t i)=input (t j) ∧ t i≠t j)=true) :
    q i≠q j := by
  obtain ⟨hi,hj,e,n⟩ := of_decide_eq_true a
  intro same
  have v := h.read i hi
  rw [same,e,h.read j hj] at v
  exact apartOutput hi hj n e (congrArg (fun m : Move k => (m.1,m.2.1)) (Option.some.inj v).symm)

theorem forward (i j : ℕ) (a : decide (t i<8 ∧ t i=t j)=true) (x : q i=q j) :
    q (i+1)=q (j+1) := by
  obtain ⟨hi,e⟩ := of_decide_eq_true a
  have v := h.read i hi
  rw [x,e,h.read j (by rwa [←e])] at v
  exact congrArg (fun m : Move k => m.2.2) (Option.some.inj v).symm

theorem lower (g : ℕ) (l : List ℕ)
    (a : decide (g<8)=true ∧ l.all (fun i => t i==g)=true)
    (c : Clique q l) : l.length ≤ size M g := by
  have sub : (l.map q).toFinset ⊆ bucket M g := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hj)
    have e : t i=g := eq_of_beq (List.all_eq_true.mp a.2 i hi)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    unfold output
    rw [←e,h.read i (by rw [e];exact of_decide_eq_true a.1)]
    rfl
  have v := Finset.card_le_card sub
  rwa [List.toFinset_card_of_nodup (distinct c),List.length_map] at v

theorem fill (g : ℕ) (l : List ℕ)
    (a : decide (g<8)=true ∧ l.all (fun i => t i==g)=true)
    (c : Clique q l) (u : size M g ≤ l.length) (i : ℕ) (e : t i=g) :
    ¬Avoid q i l := by
  intro bad
  have v := h.lower g (i::l) ⟨a.1,by simp only [List.all_cons,e,beq_self_eq_true,a.2,Bool.and_self]⟩
    (show Clique q (i::l) from And.intro bad c)
  rw [List.length_cons] at v
  omega

end Atlas
end TM17.Next.Orbit
#print axioms TM17.Next.Orbit.cap
#print axioms TM17.Next.Orbit.Atlas.fill
