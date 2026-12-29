import Probe99
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup

/-! A structural bound on partial realizations of the R98 local control
interface. States need not be distinct, and there is no designated start. -/
namespace R99
variable {S : Type}

def Interface (μ : Rules S) (a b f g h i k l m n q : S) : Prop :=
  μ a false = some (false,true,k) ∧
  (∃ next, μ a true = some (true,true,next)) ∧
  (∃ next, μ b false = some (false,false,next)) ∧
  (∃ next, μ b true = some (true,true,next)) ∧
  (∃ next, μ f false = some (true,true,next)) ∧
  μ f true = some (true,false,m) ∧
  (∃ next, μ g false = some (false,false,next)) ∧
  μ g true = some (false,false,g) ∧
  (∃ next, μ h false = some (true,false,next)) ∧
  μ h true = some (true,false,h) ∧
  (∃ next, μ i false = some (false,true,next)) ∧
  μ i true = some (false,true,l) ∧
  (∃ next, μ k false = some (false,true,next)) ∧
  μ l false = some (false,true,f) ∧
  (∃ next, μ l true = some (true,true,next)) ∧
  μ m true = some (true,false,g) ∧
  (∃ next, μ n false = some (true,true,next)) ∧
  (∃ next, μ n true = some (true,true,next)) ∧
  μ q true = some (false,false,m) ∧
  t1 μ k b ∧ t2 μ k q ∧ t3 μ k q ∧ t4 μ q ∧ t5 μ q ∧
  t6 μ q ∧
  ∃ steps, turn μ q steps

variable {μ : Rules S} {a b f g h i k l m n q : S}

set_option maxHeartbeats 4000000 in
theorem occupied (v : Interface μ a b f g h i k l m n q) :
    ∃ names : Fin 16 → S, Function.Injective names ∧
      ∀ idx sym, (μ (names idx) sym).isSome = true ∨ (names idx = m ∧ sym = false) := by
  obtain ⟨a0,⟨_,a1⟩,⟨_,b0⟩,⟨_,b1⟩,⟨_,f0⟩,f1,⟨_,g0⟩,g1,⟨_,h0⟩,h1,⟨_,i0⟩,i1,⟨_,k0⟩,l0,⟨_,l1⟩,m1,⟨_,n0⟩,⟨_,n1⟩,q1,
    t₁,t₂,t₃,t₄,t₅,t₆,edge⟩ := v
  obtain ⟨d,o,k1,d0,o1⟩ := extract1 t₁
  obtain ⟨v,d1,v0⟩ := extract2 t₂ k1
  obtain ⟨x,o0,x0⟩ := extract3 t₃ k1 d0
  obtain ⟨e,j,w,y,dir,q0,e0,j1,alt⟩ := extract4 t₄
  obtain ⟨z,e1,_⟩ := extract5 t₅ q0
  obtain ⟨p,_,p0,p1⟩ := extract6 t₆
  obtain ⟨⟨_,j0⟩,ej⟩ := extractEdge edge q0 e0
  have jw : (dir = true → w ≠ l ∧ w ≠ d) ∧ (dir = false → w ≠ m ∧ w ≠ g) := by
    cases y <;> grind
  clear alt
  have distinct : ([a,b,f,g,h,i,k,l,m,n,q,d,o,p,e,j]).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true,
      not_or, List.nodup_nil, and_true]
    repeat' first | apply And.intro | grind
  refine ⟨([a,b,f,g,h,i,k,l,m,n,q,d,o,p,e,j]).get,fun {_ _} eq => distinct.get_inj_iff.mp eq,?_⟩
  intro idx sym
  have member := ([a,b,f,g,h,i,k,l,m,n,q,d,o,p,e,j]).get_mem idx
  generalize ([a,b,f,g,h,i,k,l,m,n,q,d,o,p,e,j]).get idx = s at member ⊢
  simp only [List.mem_cons,List.not_mem_nil] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | impossible <;>
    first | contradiction | (cases sym <;> simp [*])

theorem bound [Fintype S] (v : Interface μ a b f g h i k l m n q) :
    16 ≤ Fintype.card S := by
  obtain ⟨f,h,_⟩ := occupied v
  simpa using Fintype.card_le_of_injective f h

theorem other_bound [Fintype S] (v : Interface μ a b f g h i k l m n q)
    {st : S} {r : Bool} (missing : μ st r = none)
    (other : ¬(st = m ∧ r = false)) : 17 ≤ Fintype.card S := by
  obtain ⟨f,h,alive⟩ := occupied v
  have ns : ¬Function.Surjective f := by
    intro onto
    obtain ⟨i,rfl⟩ := onto st
    exact other (by simpa [missing] using alive i r)
  have num := Fintype.card_lt_of_injective_not_surjective f h ns
  rw [Fintype.card_fin] at num
  exact num

theorem only_hole [Fintype S] (v : Interface μ a b f g h i k l m n q)
    (small : Fintype.card S ≤ 16) {st : S} {r : Bool} (missing : μ st r = none) :
    st = m ∧ r = false := by
  by_contra other
  have := other_bound v missing other
  omega

theorem partial_bound [Fintype S] (v : Interface μ a b f g h i k l m n q)
    (wrap : μ m false ≠ none) {st : S} {r : Bool} (missing : μ st r = none) :
    17 ≤ Fintype.card S := by
  apply other_bound v missing
  rintro ⟨rfl,rfl⟩
  exact wrap missing

end R99
