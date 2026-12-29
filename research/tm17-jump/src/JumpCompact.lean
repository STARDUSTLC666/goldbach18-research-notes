import JumpRow
/-! Variant 14 bypasses Q by sending P0 to D. The O0 action needed
at the leading pair of zeros is also reached after a dual prime.
Consequently the 16-state table reports a result but cannot halt. -/
set_option autoImplicit false
set_option maxHeartbeats 7000000
namespace TM17.Jump.Compact
open Turn (point)
open Split (mark)

/-- A through P, in the same order as in the 17-state tables. -/
def table16 : Machine 16
  | 0 => (some (true,true,0),some (true,true,10))
  | 1 => (some (false,false,12),some (false,true,1))
  | 2 => (some (true,true,4),some (true,true,2))
  | 3 => (some (false,true,14),some (true,true,2))
  | 4 => (some (false,false,9),some (true,false,14))
  | 5 => (some (false,true,5),some (true,false,12))
  | 6 => (some (false,false,6),some (true,false,7))
  | 7 => (some (false,false,7),some (false,false,8))
  | 8 => (some (false,true,0),some (true,true,11))
  | 9 => (some (false,true,8),some (false,false,15))
  | 10 => (some (true,true,13),some (true,true,3))
  | 11 => (some (false,true,11),some (true,true,5))
  | 12 => (some (true,false,6),some (true,true,1))
  | 13 => (some (false,true,13),some (false,true,1))
  | 14 => (some (false,true,8),some (true,false,9))
  | _ => (some (false,false,3),some (true,false,15))

def small (x : Config 17) : Config 16 := (⟨x.1.val%16,by omega⟩,x.2)
def large (x : Config 16) : Config 17 := (x.1.castSucc,x.2)
def up (a : Move 16) : Move 17 := (a.1,a.2.1,a.2.2.castSucc)

theorem moves : ∀ s : Fin 16, ∀ b,
    act (table 14 none) s.castSucc b=(act table16 s b).map up := by decide +kernel

theorem stepLarge (x : Config 16) :
    step (table 14 none) (large x)=(step table16 x).map large := by
  change (act _ x.1.castSucc (x.2 0)).map _ = ((act _ x.1 (x.2 0)).map _).map _
  rw [moves]
  cases act table16 x.1 (x.2 0) <;> rfl

theorem matching (x : Config 16) (t : ℕ) :
    run (table 14 none) (large x) t=(run table16 x t).map large := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_add,run_add table16,ih]
    cases run table16 x t with
    | none => rfl
    | some z => exact stepLarge z

theorem down {x : Config 16} {y : Config 17} {t : ℕ}
    (h : run (table 14 none) (large x) t=some y) : run table16 x t=some (small y) := by
  rw [matching] at h
  obtain ⟨z,g,rfl⟩ := Option.map_eq_some_iff.mp h
  have cancel : small (large z)=z := by
    refine Prod.ext ?_ rfl
    exact Fin.ext (Nat.mod_eq_of_lt z.1.isLt)
  rwa [cancel]

def node (p q : ℕ) (l r : Bits) : Config 16 := small (view (point p q l (false::r)))

theorem right {p q : ℕ} (hp : 3≤p) (pr : p.Prime) (hq : 2≤q) (bad : ¬q.Prime) (l r : Bits) :
    run table16 (node p q l r) (Turn.both p q+across 14 p q (mark q)+home 14 (p-1))=
      some (node (p-1) (q+1) l r) := by
  have ng : 2≤p-width 14 := by change 2≤p-1;omega
  exact down (x:=node p q l r) (iterate_sound (nextRight 14 none (by omega) pr hq bad ng l r))

theorem left {p q : ℕ} (hp : 3≤p) (bad : ¬p.Prime) (l r : Bits) :
    run table16 (node p q l r) (Split.testTime p+(mark p+4)+home 14 (p-1))=
      some (node (p-1) (q+1) l r) := by
  have h := (compositeLeft 14 none hp bad q l r).plus (start 14 none (p:=p-1) (by omega) _ _ _)
  exact down (x:=node p q l r) (iterate_sound h)

def beginAt (n : ℕ) (l r : Bits) := small (view (input n l r))
theorem output {n : ℕ} (big : 6≤n) (ev : 2∣n) (l r : Bits) :
    (∃ a b t, Witness n (n-3) a b ∧ (∀ u v, Witness n (n-3) u v → u≤a) ∧
      run table16 (beginAt n l r) t=some (small (view (success a b l r)))) ∨
    ((¬decomposes n) ∧ ∃ t, run table16 (beginAt n l r) t=some (small (view (pair 1 (n-1) l r)))) := by
  rcases search 14 none big ev l r with ⟨a,b,w,m,t,g⟩ | ⟨miss,t,g⟩
  · exact .inl ⟨a,b,t,w,m,down (x:=beginAt n l r) (iterate_sound g)⟩
  refine .inr ⟨?_,t,down (x:=beginAt n l r) (iterate_sound g)⟩
  rintro ⟨a,b,ha,hb,sum⟩
  have hi := (odd (p:=a) big ev (a:=a) (b:=b) ⟨le_rfl,ha,hb,sum⟩).2.1
  exact miss a b ⟨by omega,ha,hb,sum⟩

theorem total : ∀ s : Fin 16, ∀ b, (act table16 s b).isSome=true := by decide +kernel

end TM17.Jump.Compact
#print axioms TM17.Jump.Compact.left
#print axioms TM17.Jump.Compact.right
#print axioms TM17.Jump.Compact.output
#print axioms TM17.Jump.Compact.total
