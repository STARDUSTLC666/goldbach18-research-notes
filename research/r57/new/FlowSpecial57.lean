import FlowReach57
set_option autoImplicit false
set_option maxHeartbeats 6400000
namespace New18.Room.Flow57
open Head Rotor34 Flow41 Orbit31 Flow54 Flow55 Flow56 Finset
variable {i j k t u a b n m r s p q L x T : ℕ}


variable {U V : Tape}

def word (t n : ℕ) := bits (run step blank t) n

lemma bits_size (X : Conf) (n : ℕ) : (bits X n).length=n := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih => rw [bits,List.length_cons,ih]

lemma word_size (t n : ℕ) : (word t n).length=n := bits_size _ _

theorem observed (h : i < n) :
    (word t n)[i]'(by rw [word_size];omega) = (visit (t+i)).2 := by
  obtain ⟨j,rfl⟩ : ∃ j,n=i+(j+1) := ⟨n-i-1,by omega⟩
  unfold word
  have e := bits_add (run step blank t) i (j+1)
  simp only [e]
  rw [List.getElem_append_right (by rw [bits_size])]
  simp only [bits_size,Nat.sub_self,bits,List.getElem_cons_zero]
  rw [visit,full_run,run_add];rfl

def catalog (T : Finset ℕ) (n : ℕ) := T.image fun t => word t n
def side (T : Finset ℕ) (n : ℕ) (c : Bool) :=
  (catalog T n).filter fun v => v++[c]∈catalog T (n+1)
def special (T : Finset ℕ) (n : ℕ) := side T n false ∩ side T n true

def branch (s b n : ℕ) := (wave s b).drop ((wave s b).length-n)

lemma after_drop (X : Conf) (d n : ℕ) :
    (bits X (d+n)).drop d=bits (run step X d) n := by
  rw [bits_add,List.drop_append_of_le_length (by rw [bits_size])]
  simp only [show (bits X d).drop d=[] by simp [bits_size],List.nil_append]

/-- Actual occurrences with both possible following symbols. -/
theorem occurrence (g : Good k) (e : 2*k=2*s+b+u) (p : 0 < s) (h : u ≤ b)
    (l : n ≤ (wave s b).length) :
    ∃ t, Flow54.start k ≤ t ∧ t+n+s+1 ≤ Flow54.start k + drag k ∧
      word t n=branch s b n ∧ word t (n+1)=branch s b n ++ [decide (0 < u)] := by
  obtain ⟨v,w,a,y⟩ := at_wave g e p h
  have f : TraceBits (gateIn u s b) (wave s b) (gateOut u s b) := by
    have m := wave_trace [false] (Control.rtape 2) u s (s-1) b
    rw [Nat.sub_add_cancel p] at m
    exact m
  let d := (wave s b).length-n
  have z : d+n=(wave s b).length := Nat.sub_add_cancel l
  have q : word (v+d) n=branch s b n := by
    rw [word,run_add,←after_drop,z,y,f.seen]
    rfl
  refine ⟨v+d,by omega,by omega,q,?_⟩
  rw [←q,word,word,bits_add,←run_add,Nat.add_assoc,z,run_add step blank v (wave s b).length,y,f.endAt]
  cases u <;> rfl

lemma branch_back (h : s+b+4 ≤ n) :
    ∃ V, (branch s b n).reverse = true::(z s ++ true::(z (b+1) ++ true::V)) := by
  rw [branch,wave_size,wave_form,show pulse (b+1)=z (b+1) ++ [true] by rfl]
  let A := [true] ++ pulse s ++ z (b+1)
  have y : 2*s+2*b+7-n ≤ A.length := by
    simp only [A,List.length_append,pulse_size,List.length_cons,List.length_nil,z,List.length_replicate]
    omega
  rw [←List.append_assoc ([true] ++ pulse s) (z (b+1)) [true],
    List.append_assoc (A ++ [true]), List.append_assoc A,
    List.drop_append_of_le_length y,List.reverse_append]
  refine ⟨(A.drop (2*s+2*b+7-n)).reverse,?_⟩
  simp [pulse,z]

lemma zeros (h : z s ++ true::U=z b ++ true::V) : s=b ∧ U=V := by
  induction s generalizing b with
  | zero => cases b <;> simp [zs,z0] at h ⊢;exact h
  | succ s ih =>
    cases b with
    | zero => simp [zs,z0] at h
    | succ b =>
      simp only [zs,List.cons_append,List.cons.injEq,true_and] at h
      obtain ⟨rfl,rfl⟩ := ih h
      exact ⟨rfl,rfl⟩

theorem decode (l : s+b+4 ≤ n) (u : a+i+4 ≤ n)
    (h : branch s b n=branch a i n) : s=a ∧ b=i := by
  obtain ⟨V,g⟩ := branch_back l
  obtain ⟨W,j⟩ := branch_back u
  rw [h,j] at g
  obtain ⟨e,f⟩ := zeros (List.cons.inj g).2
  have := (zeros f).1
  exact ⟨e.symm,by omega⟩

end New18.Room.Flow57
#print axioms New18.Room.Flow57.observed
#print axioms New18.Room.Flow57.occurrence
#print axioms New18.Room.Flow57.decode
