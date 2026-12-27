import CoupleGuard41
/-! A rotor-only invariant at arbitrary pair returns, including any
possible internal visits. Uses no primality predicate or schedule. -/
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace New18.Room.Flow41
open Rotor34
variable {p q a b n k : ℕ}

def proper (p q : ℕ) :=
  1≤p ∧ 2≤q ∧ ∃ k, p+q=2*k+4 ∧ Good k ∧
    ∀ i j, 2≤ i → 2≤j → i+j=p+q → Free i → Free j → i≤p

lemma proper.initial : proper 2 2 :=
  ⟨le_rfl.trans (by decide),le_rfl,0,rfl,by intro r v;omega,by intros;omega⟩

lemma proper.forward (s : proper p q) (hp : 2≤p) :
    proper (next p q).1 (next p q).2 := by
  obtain ⟨_,y,k,u,g,v⟩ := s
  unfold next
  split
  · rename_i h
    have ok : Rotor34.Pass (2*k+2) 2 := ⟨p,q,hp,y,by omega,by omega,h⟩
    exact ⟨by simp;omega,le_rfl,k+1,by simp;omega,g.next ok,by simp;intros;omega⟩
  rename_i h
  refine ⟨by simp;omega,by simp;omega,k,by simp;omega,g,?_⟩
  intro i j a b e f z
  have t := v i j a b (by simp at e;omega) f z
  have d : i≠p := by
    intro r
    apply h
    rw [←r,show q=j by simp at e;omega]
    exact ⟨f,z⟩
  simp;omega

lemma proper.persist (n : ℕ) (s : proper p q)
    (v : run step (pair p q) n=pair a b) : proper a b := by
  induction n using Nat.strong_induction_on generalizing p q with
  | ind n ih =>
    by_cases z : n=0
    · rw [z,run] at v
      obtain ⟨rfl,rfl⟩ := Checkpoint.injective v
      exact s
    have t := s.1
    by_cases u : p=1
    · subst p;exact (Checkpoint.unit_exclusion q (by omega) _ _ v).elim
    have x : 2≤p := by omega
    obtain ⟨i,h,r,d⟩ := next_pair x s.2.1
    by_cases l : n< i
    · have y := d n (by omega) l
      rw [v] at y
      rcases y with w|w|w
      · exact (w rfl).elim
      · cases w
      exact (w rfl).elim
    rw [show n=i+(n-i) by omega,run_add,r] at v
    exact ih (n-i) (by omega) (s.forward x) v

theorem invariant (e : run step blank n=pair p q) : proper p q := by
  by_cases h : n<26
  · exact (Checkpoint.boot_exclusion h p q e).elim
  rw [show n=26+(n-26) by omega,run_add,New18.boot] at e
  exact proper.persist _ proper.initial e

theorem crossed (e : run step blank n=pair p q) (u : p+q=2*k+4) (l : p<q) :
    Broken k := by
  obtain ⟨_,_,r,v,g,t⟩ := invariant e
  rw [show r=k by omega] at g
  refine ⟨g,?_⟩
  rintro ⟨a,b,x,y,w,_,d,f⟩
  have := t a b x y (by omega) d f
  have := t b a y x (by omega) f d
  omega

theorem bar_crossed (e : run fullStep fullBlank n=bar p q) (hp : 2≤p)
    (u : p+q=2*k+4) (l : p<q+2) : Broken k := by
  have x : run fullStep fullBlank (n+(p+6))=fullPair (p-1) (q+1) := by
    rw [run_add,e,←solid_read,←readout_run,after_solid hp,readout_pair]
  exact crossed ((full_pair_iff _ _ _).mp x) (by omega) (by omega)

end New18.Room.Flow41
#print axioms New18.Room.Flow41.invariant
#print axioms New18.Room.Flow41.crossed
#print axioms New18.Room.Flow41.bar_crossed
