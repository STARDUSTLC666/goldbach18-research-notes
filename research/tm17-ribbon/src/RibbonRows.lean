import RibbonBase
/-! Compositional semantics of the three controller words.
A successful pair changes the rest of this row into a rightward scan. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace TM17.Ribbon

def Green (s : Fin 14) := s=2 ∨ s=3
def Result (s : Fin 14) (P : Prop) := (Green s ∧ P) ∨ (s=9 ∧ ¬P)
def Input (s : Fin 14) (P : Prop) := (s=9 ∧ P) ∨ (s=13 ∧ ¬P)
def candidate (p q : ℕ) (r : Bits) := raw p (mid (raw q r))

variable {p q n : ℕ} {s : Fin 14} {P : Prop}

theorem visit (i : Input s P) (hp : 2≤p) (hq : 2≤q) :
    ∃ j, Reads s (candidate p q) j (p+q) ∧ Result j (P ∨ (p.Prime ∧ q.Prime)) := by
  rcases i with ⟨rfl,h⟩|⟨rfl,h⟩
  · have u := midD.thenDo (skipJ hq) (a:=q) (by omega)
    exact ⟨3,(skipJ hp).thenDo u le_rfl,.inl ⟨.inr rfl,.inl h⟩⟩
  by_cases a : p.Prime
  · by_cases b : q.Prime
    · have u := midC.thenDo (yes b) (a:=q) (by omega)
      exact ⟨2,(yes a).thenDo u le_rfl,.inl ⟨.inl rfl,.inr ⟨a,b⟩⟩⟩
    have u := midC.thenDo (no hq b) (a:=q) (by omega)
    exact ⟨9,(yes a).thenDo u le_rfl,.inr ⟨rfl,fun v => b ((v.resolve_left h).2)⟩⟩
  have u := midJ.thenDo (skipD hq) (a:=q) (by omega)
  exact ⟨9,(no hp a).thenDo u le_rfl,.inr ⟨rfl,fun v => a ((v.resolve_left h).1)⟩⟩

theorem resume (h : Result s P) : ∃ j, Reads s between j 0 ∧ Input j P := by
  rcases h with ⟨rfl|rfl,v⟩|⟨rfl,v⟩
  · exact ⟨9,betweenC,.inl ⟨rfl,v⟩⟩
  · exact ⟨9,betweenD,.inl ⟨rfl,v⟩⟩
  exact ⟨13,betweenJ,.inr ⟨rfl,v⟩⟩

theorem resultIff {Q : Prop} (h : Result s P) (e : P ↔ Q) : Result s Q := by
  unfold Result at *
  rwa [e] at h

def somePair (p q : ℕ) := ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b=p+q ∧ a≤p

theorem twoIff (q : ℕ) : somePair 2 q ↔ Nat.Prime 2 ∧ q.Prime := by
  constructor
  · rintro ⟨a,b,h,g,e,le⟩
    have := h.two_le
    rw [show 2=a by omega,show q=b by omega]
    exact ⟨h,g⟩
  exact fun ⟨a,b⟩ => ⟨2,q,a,b,rfl,le_rfl⟩

theorem downIff (p q : ℕ) :
    somePair (p+1) q ↔ ((p+1).Prime ∧ q.Prime) ∨ somePair p (q+1) := by
  constructor
  · rintro ⟨a,b,h,g,e,le⟩
    by_cases here : a=p+1
    · exact .inl ⟨here ▸ h,(show b=q by omega) ▸ g⟩
    exact .inr ⟨a,b,h,g,by omega,by omega⟩
  rintro (⟨h,g⟩|⟨a,b,h,g,e,le⟩)
  · exact ⟨p+1,q,h,g,rfl,le_rfl⟩
  exact ⟨a,b,h,g,by omega,by omega⟩

def scan : ℕ → ℕ → Part
  | 0,q => candidate 2 q
  | k+1,q => fun r => candidate (k+2+1) q (between (scan k (q+1) r))

theorem allPairs (k : ℕ) (i : Input s P) (hq : 2≤q) :
    ∃ j, Reads s (scan k q) j ((k+1)*(k+2+q)) ∧ Result j (P ∨ somePair (k+2) q) := by
  induction k generalizing s P q with
  | zero =>
    obtain ⟨j,f,u⟩ := visit i (p:=2) le_rfl hq
    rw [Nat.one_mul]
    exact ⟨j,f,resultIff u (by rw [twoIff])⟩
  | succ k ih =>
    obtain ⟨j,f,u⟩ := visit i (p:=k+2+1) (by omega) hq
    obtain ⟨a,g,h⟩ := resume u
    obtain ⟨z,b,l⟩ := ih h (q:=q+1) (by omega)
    refine ⟨z,f.thenDo (g.thenDo b (a:=(k+1)*(k+2+(q+1))) (by omega)) ?_,
      resultIff l ?_⟩
    · rw [show k+1+2=k+2+1 by omega,
        show k+2+1+q=k+2+(q+1) by omega,Nat.succ_mul]
      omega
    rw [show k+1+2=k+2+1 by omega,downIff (k+2) q,or_assoc]

def row (n : ℕ) (r : Bits) := openRow (scan (n-4) 2 r)
def Has (n : ℕ) := ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b=n

theorem fullRow (h : Green s) (hn : 4≤n) :
    ∃ j, Reads s (row n) j ((n-3)*n) ∧ Result j (Has n) := by
  have start : Reads s openRow 13 0 := by rcases h with rfl|rfl;exact openRowC;exact openRowD
  obtain ⟨j,g,a⟩ := allPairs (n-4) (s:=13) (P:=False) (.inr ⟨rfl,id⟩) (q:=2) le_rfl
  refine ⟨j,start.thenDo g ?_,resultIff a ?_⟩
  · rw [show n-4+1=n-3 by omega,show n-4+2+2=n by omega,zero_add]
  rw [false_or]
  exact ⟨fun ⟨p,q,hp,hq,e,_⟩ => ⟨p,q,hp,hq,by omega⟩,
    fun ⟨p,q,hp,hq,e⟩ => ⟨p,q,hp,hq,by omega,by have := hq.two_le;omega⟩⟩

end TM17.Ribbon
#print axioms TM17.Ribbon.visit
#print axioms TM17.Ribbon.allPairs
#print axioms TM17.Ribbon.fullRow
