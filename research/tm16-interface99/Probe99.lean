import Std
/-! Six short tests of the R98 control interface.  Tape lists run outwards,
with current symbol first on the right. All probes are padded by at least as
many cells as the move bound, hence no choice of directions reads an unrepresented cell.
In an action (write, direction, next) the direction true is right. -/
namespace R99
variable {S : Type}
abbrev Rules (S : Type) := S → Bool → Option (Bool × Bool × S)
structure Loc (S : Type) where
  s : S
  l : List Bool
  r : List Bool

def move (x : Loc S) (w d : Bool) (u : S) : Loc S :=
  if d then ⟨u,w :: x.l,x.r.tail⟩
  else ⟨u,x.l.tail,x.l.headD false :: w :: x.r.tail⟩

def within (m : Rules S) (x y : Loc S) : Nat → Prop
  | 0 => x = y
  | n + 1 => x = y ∨ ∃ w d u, m x.s (x.r.headD false) = some (w,d,u) ∧ within m (move x w d u) y n

variable {m : Rules S} {a b d o e p q j k : S}

def t1 (m : Rules S) (k b : S) := within m
  ⟨k,[false,false,false],[true,false,true]⟩
  ⟨b,[true,false,false,false,false,false],[]⟩ 3

theorem extract1 (t : t1 m k b) :
    ∃ d o, m k true = some (false,true,d) ∧ m d false = some (false,true,o) ∧
      m o true = some (true,true,b) := by
  obtain eq | ⟨w,r,d,h,t⟩ := t
  · cases eq
  obtain eq | ⟨w',r',o,h',t⟩ := t
  · cases r <;> simp [move] at eq
  obtain eq | ⟨w'',r'',z,h'',he⟩ := t
  · cases r <;> cases r' <;> simp [move] at eq
  change move _ w'' r'' z = _ at he
  cases r <;> cases r' <;> cases r'' <;> simp [move] at he
  rcases he with ⟨rfl,rfl,rfl,rfl⟩
  exact ⟨_,_,h,h',h''⟩

def t2 (m : Rules S) (k q : S) := within m
  ⟨k,[false,false,false],[true,true,false]⟩
  ⟨q,[false,false],[false,true,true,false]⟩ 3

theorem extract2 (t : t2 m k q) (k1 : m k true = some (false,true,d)) :
    ∃ p, m d true = some (true,false,p) ∧ m p false = some (true,false,q) := by
  obtain eq | ⟨w,r,x,h,t⟩ := t
  · cases eq
  change m k true = _ at h
  rw [k1] at h
  cases h
  obtain eq | ⟨w',r',p,h',t⟩ := t
  · simp [move] at eq
  obtain eq | ⟨w'',r'',z,h'',he⟩ := t
  · cases r' <;> simp [move] at eq
  change move _ w'' r'' z = _ at he
  cases r' <;> cases r'' <;> simp [move] at he
  rcases he with ⟨rfl,rfl,rfl⟩
  exact ⟨_,h',h''⟩

def t3 (m : Rules S) (k q : S) := within m
  ⟨k,[false,false,false,false],[true,false,false,false]⟩
  ⟨q,[false,false,false,false],[false,true,true,false]⟩ 4

theorem extract3 (t : t3 m k q) (k1 : m k true = some (false,true,d))
    (d0 : m d false = some (false,true,o)) :
    ∃ x, m o false = some (true,false,x) ∧ m x false = some (true,false,q) := by
  obtain eq | ⟨a₁,b₁,c₁,f₁,t⟩ := t
  · cases eq
  change m k true = _ at f₁
  rw [k1] at f₁
  cases f₁
  obtain eq | ⟨a₂,b₂,c₂,f₂,t⟩ := t
  · simp [move] at eq
  change m d false = _ at f₂
  rw [d0] at f₂
  cases f₂
  obtain eq | ⟨v,r,x,g,t⟩ := t
  · simp [move] at eq
  obtain eq | ⟨w,s,z,h,he⟩ := t
  · cases r <;> simp [move] at eq
  change move _ w s z = _ at he
  cases r <;> cases s <;> simp [move] at he
  rcases he with ⟨rfl,rfl,rfl⟩
  exact ⟨_,g,h⟩

def t4 (m : Rules S) (q : S) := within m
  ⟨q,[false,true,true,false],[false,true,false,false]⟩
  ⟨q,[true,false],[false,true,false,true,false,false]⟩ 4

theorem extract4 (t : t4 m q) :
    ∃ e j w y dir, m q false = some (false,false,e) ∧ m e false = some (y,false,j) ∧
      m j true = some (false,dir,w) ∧
      ((dir = true ∧ m w y = some (true,false,q)) ∨
       (dir = false ∧ m w true = some (true,true,q))) := by
  obtain eq | ⟨a₁,b₁,e,f₁,t⟩ := t
  · cases eq
  obtain eq | ⟨y,b₂,j,f₂,t⟩ := t
  · cases b₁ <;> simp [move] at eq
  obtain eq | ⟨v,r,w,g,t⟩ := t
  · cases b₁ <;> cases b₂ <;> simp [move] at eq
  obtain eq | ⟨u,s,z,h,he⟩ := t
  · cases b₁ <;> cases b₂ <;> cases r <;> simp [move] at eq
  change move _ u s z = _ at he
  cases b₁ <;> cases b₂ <;> cases r <;> cases s <;> simp [move] at he
  · rcases he with ⟨rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨_,_,_,_,_,f₁,f₂,g,Or.inr ⟨rfl,h⟩⟩
  · rcases he with ⟨rfl,rfl,rfl,rfl⟩
    exact ⟨_,_,_,_,_,f₁,f₂,g,Or.inl ⟨rfl,h⟩⟩

def t5 (m : Rules S) (q : S) := within m
  ⟨q,[true,false,false],[false,false,false]⟩
  ⟨q,[false,false],[false,true,false,false]⟩ 3

theorem extract5 (t : t5 m q) (q0 : m q false = some (false,false,e)) :
    ∃ z, m e true = some (false,true,z) ∧ m z false = some (true,false,q) := by
  obtain eq | ⟨w,r,x,h,t⟩ := t
  · cases eq
  change m q false = _ at h
  rw [q0] at h
  cases h
  obtain eq | ⟨w',r',p,h',t⟩ := t
  · simp [move] at eq
  obtain eq | ⟨w'',r'',z,h'',he⟩ := t
  · cases r' <;> simp [move] at eq
  change move _ w'' r'' z = _ at he
  cases r' <;> cases r'' <;> simp [move] at he
  rcases he with ⟨rfl,rfl,rfl⟩
  exact ⟨_,h',h''⟩

/-- A common entry p can finish a short scan at the same Q. -/
def t6 (μ : Rules S) (q : S) := ∃ p,
  within μ ⟨p,[false],[false]⟩ ⟨q,[],[false,true]⟩ 1 ∧
  within μ ⟨p,[false,false],[true,false]⟩ ⟨q,[false,false],[true,true]⟩ 2

theorem extract6 (t : t6 m q) :
    ∃ p z, m p false = some (true,false,q) ∧ m p true = some (true,true,z) := by
  obtain ⟨p,t,t'⟩ := t
  obtain eq | ⟨a,b,c,f,ef⟩ := t
  · cases eq
  obtain eq | ⟨w,r,x,h,t'⟩ := t'
  · cases eq
  obtain eq | ⟨w',r',v,h',he⟩ := t'
  · cases r <;> simp [move] at eq
  change move _ a b c = _ at ef
  cases b <;> simp [move] at ef
  rcases ef with ⟨rfl,rfl⟩
  change move _ w' r' v = _ at he
  cases r <;> cases r' <;> simp [move] at he
  rcases he with ⟨rfl,rfl,rfl⟩
  exact ⟨_,_,f,h⟩

/-- A rightward move occurs in at most n moves, starting on an all-zero
left half tape. All earlier moves are left, so each read is zero. -/
def turn (m : Rules S) (q : S) : Nat → Prop
  | 0 => False
  | n + 1 => ∃ w d p, m q false = some (w,d,p) ∧ (d = true ∨ turn m p n)

theorem stripTurn {y : Bool} (h : ∃ n, turn m q n)
    (q0 : m q false = some (y,false,e)) : ∃ n, turn m e n := by
  obtain ⟨_|n,t⟩ := h
  · exact False.elim t
  obtain ⟨w,r,v,g,t⟩ := t
  rw [q0] at g
  cases g
  exact ⟨n,t.resolve_left (by decide)⟩

theorem extractEdge {y : Bool} (h : ∃ n, turn m q n)
    (q0 : m q false = some (false,false,e))
    (e0 : m e false = some (y,false,j)) :
    (∃ i, m j false = some i) ∧ e ≠ j := by
  have he := stripTurn h q0
  have hj := stripTurn he e0
  constructor
  · obtain ⟨_|n,t⟩ := hj
    · exact False.elim t
    obtain ⟨w,r,v,g,_⟩ := t
    exact ⟨_,g⟩
  · intro eq
    subst j
    obtain ⟨n,t⟩ := he
    clear hj
    induction n with
    | zero => exact t
    | succ n ih =>
      obtain ⟨w,r,v,g,t⟩ := t
      rw [e0] at g
      cases g
      exact ih (t.resolve_left (by decide))

end R99
