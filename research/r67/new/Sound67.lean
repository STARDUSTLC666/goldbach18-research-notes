import Check67
/-! Every successful Boolean check yields a closed set of tape
descriptions with an accepted input. All witnesses are rechecked. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
namespace Goldbach18.Check67
open Cross49 Patch60 Masks61 Change62 RMask64 Logic67

def live (N : List Node) : Live := fun s i j => ∃ xs, (s,i,j,xs) ∈ N

variable {A : Machine 18} {E : Graph} {N : List Node}
  {i j k p q t : ℕ} {b a w : Bool} {u : Fin 18}

lemma has_sound (h : has E i b j=true) : (b,j) ∈ E i := by
  obtain ⟨⟨x,y⟩,e,d⟩ := List.any_eq_true.mp h
  obtain ⟨rfl,rfl⟩ := of_decide_eq_true d
  exact e

lemma path_sound {l : Bits} (h : path E i l=true) : Accept E i l := by
  induction l generalizing i with
  | nil => exact has_sound h
  | cons b l ih =>
    rw [path] at h
    obtain ⟨⟨x,y⟩,e,d⟩ := List.any_eq_true.mp h
    obtain ⟨f,g⟩ := Bool.and_eq_true_iff.mp d
    have : x=b := of_decide_eq_true f
    subst b
    exact ⟨y,e,ih g⟩

lemma begin_sound (h : beginOK E p q N=true) :
    ∃ i j, live N 14 i j ∧ Accept E i [] ∧ Accept E j (one (p+1) (false::one (q+1) [])) := by
  cases N with
  | nil => contradiction
  | cons x l =>
    obtain ⟨s,i,j,xs⟩ := x
    rw [beginOK] at h
    obtain ⟨a,r⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨b,t⟩ := Bool.and_eq_true_iff.mp a
    have : s=14 := of_decide_eq_true b
    subst s
    exact ⟨i,j,⟨xs,List.mem_cons_self⟩,path_sound t,path_sound r⟩

lemma align_sound {α β : Type} {f : α → β → Bool} {l : List α} {r : List β}
    (h : align f l r=true) {x : α} (e : x ∈ l) : ∃ y, f x y=true := by
  induction l generalizing r with
  | nil => cases e
  | cons a l ih =>
    cases r with
    | nil => contradiction
    | cons b r =>
      rw [align] at h
      obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
      rcases List.mem_cons.mp e with rfl|u
      · exact ⟨b,h1⟩
      exact ih h2 u

lemma right_sound (h : rightOK E N u w i t k=true) :
    ∃ l, live N u l t ∧ (w,i) ∈ E l := by
  unfold rightOK at h
  cases e : N[k]? with
  | none => rw [e] at h; contradiction
  | some n =>
    obtain ⟨v,l,r,xs⟩ := n
    rw [e] at h
    obtain ⟨d,g⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨rfl,rfl⟩ := of_decide_eq_true d
    exact ⟨l,⟨xs,List.mem_of_getElem? e⟩,has_sound g⟩

lemma left_sound (h : leftOK E N u w t (a,i) k=true) :
    ∃ r q, live N u i r ∧ (a,q) ∈ E r ∧ (w,t) ∈ E q := by
  unfold leftOK at h
  cases e : N[k]? with
  | none => rw [e] at h; contradiction
  | some n =>
    obtain ⟨v,l,r,xs⟩ := n
    rw [e] at h
    obtain ⟨d,g⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨rfl,rfl⟩ := of_decide_eq_true d
    obtain ⟨⟨x,y⟩,f,z⟩ := List.any_eq_true.mp g
    obtain ⟨m,n⟩ := Bool.and_eq_true_iff.mp z
    have : x=a := of_decide_eq_true m
    subst x
    exact ⟨r,y,⟨xs,List.mem_of_getElem? e⟩,f,has_sound n⟩

theorem closed (h : N.all (rowOK A E N)=true) : Closed A E (live N) := by
  intro s i j d b t e
  obtain ⟨xs,f⟩ := d
  have g : align (relay A E N s i) (E j) xs=true := List.all_eq_true.mp h _ f
  obtain ⟨ks,ok⟩ := align_sound g e
  unfold relay at ok
  cases m : act A s b with
  | none => simp only [m] at ok; contradiction
  | some mv =>
    obtain ⟨w,dir,u⟩ := mv
    refine ⟨w,dir,u,rfl,?_⟩
    cases dir with
    | false =>
      simp only [m] at ok
      intro a l el
      obtain ⟨k,kok⟩ := align_sound ok el
      exact left_sound kok
    | true =>
      simp only [m] at ok
      cases ks with
      | nil => contradiction
      | cons k tail =>
        cases tail with
        | nil => exact right_sound ok
        | cons => contradiction

variable {s : Start} {d : Cert} {z : Fin 18}

theorem reject {n : ℕ} {M : Machine n} {e : Fin 18 → Fin n} {y : Fin n}
    (ok : verify s d=true) (h : Extends (table s d) M e) : ¬Valid M (e 14) y := by
  unfold verify at ok
  obtain ⟨a,r⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨b,t⟩ := Bool.and_eq_true_iff.mp a
  let : Decidable (Terminates d.p d.q) := by unfold Terminates; infer_instance
  obtain ⟨hp,hq,odd⟩ := of_decide_eq_true b
  obtain ⟨i,j,live,left,right⟩ := begin_sound t
  exact Logic67.reject h hp hq odd (closed r) live left right

theorem sound {w : Word} (ok : verify s d=true) (h : w ∈ space (plan s true true))
    (hit : (RMask64.mask d.cube (row w)).testBit (w 34).val=true) : ¬Valid (machine w) 14 z := by
  exact reject (e:=id) (y:=z) ok (covered (member h hit))

end Goldbach18.Check67
#print axioms Goldbach18.Check67.has_sound
#print axioms Goldbach18.Check67.path_sound
#print axioms Goldbach18.Check67.begin_sound
#print axioms Goldbach18.Check67.align_sound
#print axioms Goldbach18.Check67.right_sound
#print axioms Goldbach18.Check67.left_sound
#print axioms Goldbach18.Check67.closed
#print axioms Goldbach18.Check67.reject
#print axioms Goldbach18.Check67.sound
