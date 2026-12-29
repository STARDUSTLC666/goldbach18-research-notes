import RestartWheel
import CutPair
/-! The reset discards two candidates per smaller odd prime.
Its cutoff still covers at least one ordered representation on every
soluble next row, without any hypothesis about other even numbers. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace TM17.Restart

def left (p q : ℕ) := p+q-1-2*count p
def right (p : ℕ) := 3+2*count p

theorem shortRows : ∀ i : Fin 97, 8≤i.val → 2∣i.val →
    (i.val-3).Prime ∨ (i.val-5).Prime ∨ (22≤i.val ∧ (i.val-7).Prime) := by
  decide +kernel

theorem shape {p q : ℕ} (hp : 3≤p) (hq : 3≤q) (op : p%2=1) (oq : q%2=1) :
    5≤left p q ∧ 3≤right p ∧ left p q%2=1 ∧ right p%2=1 ∧
      left p q+right p=p+q+2 := by
  have := coarse hp op
  unfold left right
  omega

theorem coverage {p q : ℕ} (hp : 3≤p) (hq : 3≤q) (op : p%2=1) (oq : q%2=1) :
    Cut.covers (p+q+2) (left p q) := by
  obtain ⟨lo,_,odd,_,_⟩ := shape hp hq op oq
  obtain ⟨a,b⟩ := bound op
  by_cases good : p+q+2 ≤ 2*left p q+3
  · exact Cut.coversFrom (by omega) (by omega) (.inr ⟨good,odd⟩)
  have range : p+q+2<97 := by unfold left at good;omega
  have start : 22≤p+q+2 → 7≤left p q := by unfold left;omega
  have s := shortRows ⟨p+q+2,range⟩ (by change 8≤p+q+2;omega) (by change 2∣p+q+2;omega)
  change (p+q+2-3).Prime ∨ (p+q+2-5).Prime ∨ (22≤p+q+2 ∧ (p+q+2-7).Prime) at s
  intro _
  rcases s with x|y|⟨z,u⟩
  · exact ⟨3,_,by decide,x,by omega,le_rfl,by omega,by omega⟩
  · exact ⟨5,_,by decide,y,by omega,by decide,by omega,lo⟩
  exact ⟨7,_,by decide,u,by omega,by decide,by omega,start z⟩

end TM17.Restart
#print axioms TM17.Restart.shortRows
#print axioms TM17.Restart.shape
#print axioms TM17.Restart.coverage
