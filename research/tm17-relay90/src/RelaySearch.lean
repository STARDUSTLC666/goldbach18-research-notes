import RelayView
/-! Complete unbounded search on a single fixed, finite seed. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace TM17.Relay.Search
open Repeat

def row (n : ℕ) (x : Config 17) :=
  ∃ p q, 1≤p ∧ 3≤q ∧ p%2=1 ∧ q%2=1 ∧ p+q=n ∧ Cut.covers n p ∧ x=input p q

def behavior (n : ℕ) (x : Config 17) :=
  (Cut.hasPair n → ∃ y, reaches table x y ∧ row (n+2) y) ∧
  (¬Cut.hasPair n → cycleFrom table x)

theorem prior {n : ℕ} {x y : Config 17} (r : reaches table x y)
    (g : behavior n y) : behavior n x := by
  constructor
  · intro h
    obtain ⟨z,u,f⟩ := g.1 h
    exact ⟨z,r.trans u,f⟩
  exact fun h => cycleFrom.start r (g.2 h)

theorem complete {n : ℕ} {x : Config 17} (h : row n x) : behavior n x := by
  obtain ⟨p,q,hp,hq,op,oq,sum,cov,rfl⟩ := h
  induction p using Nat.strong_induction_on generalizing q with
  | ind p ih =>
    by_cases tiny : p=1
    · subst p
      obtain ⟨g,b⟩ := cycle q (by omega) [] []
      exact ⟨fun ok => (Cut.ended (by omega) (cov ok)).elim,
        fun _ => ⟨_,g.reaches,b.reaches⟩⟩
    have lo : 3≤p := by omega
    by_cases hit : p.Prime ∧ q.Prime
    · have g := (advance lo hq hit.1 hit.2 [] []).reaches
      rw [padded] at g
      obtain ⟨a,b,c,d,e⟩ := Restart.shape lo hq op oq
      have cut := Restart.coverage lo hq op oq
      subst n
      exact ⟨fun _ => ⟨input (Restart.left p q) (Restart.right p),g,
        _,_,by omega,b,c,d,e,cut,rfl⟩,fun no => (no ⟨p,q,hit.1,hit.2,rfl⟩).elim⟩
    have bad : ¬Cut.hit n p := by
      rintro ⟨_,pr,qr⟩
      exact hit ⟨pr,by rwa [show n-p=q by omega] at qr⟩
    have cut := Cut.keeps cov bad (.inr ⟨rfl,op⟩)
    have g := (reject lo hq hit [] []).reaches
    apply prior g
    exact ih (p-2) (by omega) (q+2) (by omega) (by omega) (by omega) (by omega) (by omega) cut

theorem initialRow : row 6 seed :=
  ⟨3,3,by decide,by decide,by decide,by decide,rfl,
    Cut.coversFrom (by decide) (by decide) (by decide),rfl⟩

theorem system : Repeat.Search table seed row where
  init := initialRow
  support := support
  span := by
    rintro n x ⟨p,q,_,_,_,_,rfl,_,rfl⟩
    exact width p q
  advance := fun h => (complete h).1
  failed := fun h => (complete h).2

theorem equivalence :
    ((∃ t, repeatAt table seed t) ↔ ∃ n, bad n) ∧
    (∀ t, repeatAt table seed t → ∃ n, bad n ∧ n≤2*t+4) ∧
    (Function.Injective (run table seed) ↔ goldbach) :=
  criterion system

end TM17.Relay.Search
#print axioms TM17.Relay.Search.complete
#print axioms TM17.Relay.Search.system
#print axioms TM17.Relay.Search.equivalence
