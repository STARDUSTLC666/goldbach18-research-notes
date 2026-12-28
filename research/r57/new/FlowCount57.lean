import FlowSpecial57
set_option autoImplicit false
set_option maxHeartbeats 6400000
namespace New18.Room.Flow57
open Head Rotor34 Flow41 Orbit31 Flow54 Flow55 Flow56 Finset
variable {i j k t u a b n m r s p q L x T : ℕ}


noncomputable def times (x : ℕ) : Finset ℕ := by
  classical
  exact (range (Flow54.start (6*x))).filter (fun t => ∃ j, 3*x ≤ j ∧ j < 6*x ∧
    Flow54.start j ≤ t ∧ t+(8*x+2) ≤ Flow54.start j + drag j)
def labels (x : ℕ) := Ico (2*x) (3*x) ×ˢ Ico x (2*x)
def code (n : ℕ) (p : ℕ × ℕ) := branch p.1 (2*p.2) n

lemma frame (h : (s,b)∈labels x) :
    2*x ≤ s ∧ s < 3*x ∧ x ≤ b ∧ b < 2*x := by
  simpa only [labels,mem_product,mem_Ico,and_assoc] using h

theorem copies (g : Good (6*x)) (h : (s,b)∈labels x)
    (l0 : 7*x+1 ≤ n) (v : n ≤ 8*x+1) (a : i ≤ x) :
    ∃ t, Flow54.start (s+b+i) ≤ t ∧ t+n < Flow54.start (s+b+i+1) ∧ t∈times x ∧
      word t n=branch s (2*b) n ∧ word t (n+1)=branch s (2*b) n ++ [decide (0 < i)] := by
  obtain ⟨_,_,_,_⟩ := frame h
  obtain ⟨t,l,u,m,e⟩ := occurrence (g.mono (show s+b+i≤6*x by omega))
    (s:=s) (b:=2*b) (u:=2*i) (n:=n) (by omega) (by omega) (by omega)
    (by rw [wave_size];omega)
  simp only [show (0<2*i) ↔ (0 < i) by omega] at e
  have d := (diagonal (g.mono (show s+b+i≤6*x by omega)) (by omega)).stops
  rw [show later (s+b+i) (s+b+i)=Flow54.start (s+b+i) by simp [later,atRow,Flow54.start]] at d
  have y := Flow44.time_le (show s+b+i+1 ≤ 6*x by omega)
  change Flow54.start (s+b+i+1) ≤ Flow54.start (6*x) at y
  refine ⟨t,l,by omega,?_,m,e⟩
  classical
  unfold times
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),s+b+i,by omega,by omega,l,by omega⟩

theorem special_label (g : Good (6*x)) (h : (s,b)∈labels x) (l0 : 7*x+1 ≤ n) (v : n ≤ 8*x+1) :
    code n (s,b)∈special (times x) n := by
  have := frame h
  obtain ⟨t,_,l,u,a,w⟩ := copies g h l0 v (show 0 ≤ x by omega)
  obtain ⟨j,_,d,y,_,f⟩ := copies g h l0 v (show 1 ≤ x by omega)
  have e : code n (s,b) ∈ catalog (times x) n := mem_image.mpr ⟨t,u,a⟩
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨e,mem_image.mpr ⟨t,u,w⟩⟩,
    mem_filter.mpr ⟨e,mem_image.mpr ⟨j,y,f⟩⟩⟩

theorem many_special (g : Good (6*x)) (l : 7*x+1 ≤ n) (v : n ≤ 8*x+1) :
    x^2 ≤ (special (times x) n).card := by
  have z : (labels x).card=x^2 := by
    rw [labels,card_product,Nat.card_Ico,Nat.card_Ico,
      show 3*x-2*x=x by omega,show 2*x-x=x by omega,pow_two]
  rw [←z]
  apply card_le_card_of_injOn (code n)
  · rintro ⟨s,b⟩ h
    exact special_label g h l v
  rintro ⟨s,b⟩ h ⟨a,i⟩ q d
  have := frame h
  have := frame q
  obtain ⟨e,f⟩ := Flow57.decode (s:=s) (b:=2*b) (a:=a) (i:=2*i) (n:=n)
    (by omega) (by omega) d
  exact Prod.ext e (show b=i by omega)

def extendSet (T : Finset ℕ) (n : ℕ) (b : Bool) := (side T n b).image fun w => w++[b]

lemma extend_card (T : Finset ℕ) (n : ℕ) (b : Bool) : (extendSet T n b).card=(side T n b).card := by
  apply card_image_iff.mpr
  exact fun _ _ _ _ h => List.append_cancel_right h

lemma extend_sub (T : Finset ℕ) (n : ℕ) (b : Bool) : extendSet T n b ⊆ catalog T (n+1) := by
  intro y h
  obtain ⟨w,e,rfl⟩ := mem_image.mp h
  exact (mem_filter.mp e).2

lemma no_overlap (T : Finset ℕ) (n : ℕ) : Disjoint (extendSet T n false) (extendSet T n true) := by
  apply disjoint_left.mpr
  intro t h d
  obtain ⟨w,_,rfl⟩ := mem_image.mp h
  obtain ⟨y,_,a⟩ := mem_image.mp d
  have := congrArg List.reverse a
  simp at this

lemma split_set (T : Finset ℕ) (n : ℕ) : side T n false ∪ side T n true=catalog T n := by
  ext w
  simp only [side,mem_union,mem_filter]
  refine ⟨fun h => h.elim And.left And.left,?_⟩
  intro h
  obtain ⟨t,p,e⟩ := mem_image.mp h
  have d : word t (n+1)∈catalog T (n+1) := mem_image.mpr ⟨t,p,rfl⟩
  have y : word t (n+1)=w++[(run step blank (t+n)).h] := by
    rw [←e,word,word,bits_add,run_add step blank t n];rfl
  rw [y] at d
  cases b : (run step blank (t+n)).h <;> rw [b] at d
  · exact Or.inl ⟨h,d⟩
  exact Or.inr ⟨h,d⟩

theorem growth (T : Finset ℕ) (n : ℕ) :
    (catalog T n).card+(special T n).card ≤ (catalog T (n+1)).card := by
  have a := card_le_card (union_subset (extend_sub T n false) (extend_sub T n true))
  rw [card_union_of_disjoint (no_overlap T n),extend_card,extend_card,
    ←card_union_add_card_inter,split_set] at a
  exact a

lemma accumulate (g : Good (6*x)) (h : m ≤ x) :
    m*x^2 ≤ (catalog (times x) (7*x+1+m)).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    have z := many_special g (show 7*x+1 ≤ 7*x+1+m by omega) (by omega)
    rw [←Nat.add_assoc,Nat.succ_mul]
    exact (Nat.add_le_add (ih (by omega)) z).trans (growth _ _)

theorem cubic (g : Good (6*x)) :
    x^3 ≤ (catalog (times x) (8*x+1)).card := by
  rw [show 8*x+1=7*x+1+x by omega,show 3=2+1 by omega,pow_succ']
  exact accumulate g le_rfl

end New18.Room.Flow57
#print axioms New18.Room.Flow57.copies
#print axioms New18.Room.Flow57.special_label
#print axioms New18.Room.Flow57.many_special
#print axioms New18.Room.Flow57.growth
#print axioms New18.Room.Flow57.cubic
