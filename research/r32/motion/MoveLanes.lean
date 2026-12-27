import MoveRuns
/-! Four consecutive directional runs, with the first and last
one step shorter than the two middle ones. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace New18.Motion
variable {t n i j : ℕ} {x y : Conf} {d : Bool}

def Segment (d : Bool) (t n : ℕ) := ∀ a, t≤a → a<t+n → move a=d

lemma extend (u : run step blank t=x) (v : Sweep d x y n) :
    run step blank (t+n)=y ∧ Segment d t n := by
  constructor
  · rw [run_add,u,v.1]
  intro a l h
  rw [direction_ok,direction,show a=t+(a-t) by omega,run_add,u]
  exact v.2 _ (by omega)

structure Lanes (s n : ℕ) : Prop where
  first : Segment true s (n+1)
  second : Segment false (s+n+1) (n+2)
  third : Segment true (s+2*n+3) (n+2)
  fourth : Segment false (s+3*n+5) (n+1)

theorem sweep_layer (u : run step blank t = pair n 2) (h : 4≤n) : Lanes t n := by
  let l : Tape := [false]
  let r := Control.rtape 2
  rw [←Control.at_pair] at u
  obtain ⟨a,v⟩ := extend u (initialRight l r (by omega : 2≤n))
  rw [show n-1=n-2+1 by omega] at a
  obtain ⟨b,w⟩ := extend a (initialLeft l r 0 (n-2))
  rw [show n-2=n-3+1 by omega] at b
  obtain ⟨c,y⟩ := extend b (retryRight l r (n-3))
  have z := (extend c (initialLeft l r 1 (n-3))).2
  exact ⟨v,fun m a b => w m (by omega) (by omega),fun m a b => y m (by omega) (by omega),
    fun m a b => z m (by omega) (by omega)⟩

lemma Lanes.awake (r : Lanes t n) (h : 4≤n) (l : i≤t+4*n+4) : ¬alarm i := by
  intro a
  obtain ⟨k,f,o⟩ := (alarm_iff _).mp a
  have b := (alarm_iff (t+4*n+4)).mpr ⟨k,f,by omega⟩
  exact b.1 ((r.fourth _ (by omega) (by omega)).trans (r.fourth _ (by omega) (by omega)).symm)

def Early (x : ℕ) := ∀ m, m≤x → m%2=0 → 4≤m → Represents m
lemma Early.less (g : Early n) (h : i≤n) : Early i :=
  fun m l => g m (l.trans h)

lemma lanes_of (g : Early n) (h : 4≤n) (e : n%2=0) : ∃ s, Lanes s n := by
  obtain ⟨s,u⟩ := reach_layer ordinary_checked (n:=n+2) (by omega) (by omega) (by
    intro m l v
    exact g m (by omega) v)
  rw [Nat.add_sub_cancel] at u
  exact ⟨s,sweep_layer u h⟩

def Word (i j : ℕ) (a b c : Bool) := ∃ s, ¬alarm s ∧
    move s=a ∧ move (s+i)=b ∧ move (s+i+j)=c

def extent (i j : ℕ) := max 4 (2*((i+j+1)/2))

lemma extent_ok (i j : ℕ) :
    4≤extent i j ∧ i+j≤extent i j ∧ extent i j%2=0 := by
  unfold extent
  omega

theorem single_turn (hi : 0<i) (hj : 0<j) (g : Early (extent i j))
    (a b c : Bool) (z : a=b ∨ b=c) : Word i j a b c := by
  obtain ⟨h,d,e⟩ := extent_ok i j
  obtain ⟨s,r⟩ := lanes_of g h e
  cases a <;> cases b <;> cases c
  · exact ⟨s+extent i j+1,r.awake h (by omega),r.second _ (by omega) (by omega),
      r.second _ (by omega) (by omega),r.second _ (by omega) (by omega)⟩
  · exact ⟨s+2*extent i j+2-i,r.awake h (by omega),r.second _ (by omega) (by omega),
      r.second _ (by omega) (by omega),r.third _ (by omega) (by omega)⟩
  · simp at z
  · exact ⟨s+2*extent i j+2,r.awake h (by omega),r.second _ (by omega) (by omega),
      r.third _ (by omega) (by omega),r.third _ (by omega) (by omega)⟩
  · exact ⟨s+extent i j,r.awake h (by omega),r.first _ (by omega) (by omega),
      r.second _ (by omega) (by omega),r.second _ (by omega) (by omega)⟩
  · simp at z
  · exact ⟨s+extent i j-i,r.awake h (by omega),r.first _ (by omega) (by omega),
      r.first _ (by omega) (by omega),r.second _ (by omega) (by omega)⟩
  · exact ⟨s,r.awake h (by omega),r.first _ (by omega) (by omega),
      r.first _ (by omega) (by omega),r.first _ (by omega) (by omega)⟩
end New18.Motion
#print axioms New18.Motion.sweep_layer
#print axioms New18.Motion.single_turn
