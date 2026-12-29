import OrbitFix
import HistoryBlank
/-! Read one representative of each slot. Of the 34 successor equations,
two allow an alternative. Check the complete tables and the state count. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000
namespace TM17.Next.Orbit
open Touch History
variable {k : ℕ} {M : Machine k} {q : ℕ → Fin k}

def repAt : Fin 17 → Bool → ℕ
  | 0, false => 15
  | 0, true => 16
  | 1, false => 9
  | 1, true => 8
  | 2, false => 316
  | 2, true => 291
  | 3, false => 0
  | 3, true => 244
  | 4, false => 2
  | 4, true => 43
  | 5, false => 51
  | 5, true => 5
  | 6, false => 12
  | 6, true => 11
  | 7, false => 32
  | 7, true => 13
  | 8, false => 14
  | 8, true => 3
  | 9, false => 287
  | 9, true => 254
  | 10, false => 17
  | 10, true => 38
  | 11, false => 24
  | 11, true => 4
  | 12, false => 6
  | 12, true => 10
  | 13, false => 146
  | 13, true => 18
  | 14, false => 40
  | 14, true => 1
  | 15, false => 253
  | 15, true => 245
  | _, false => 255
  | _, true => 290

def name (q : ℕ → Fin k) (i : Fin 17) := q (repAt i false)

theorem representative : ∀ i b,
    chart (repAt i b) < 8 ∧ input (chart (repAt i b))=b ∧
    (write (chart (repAt i b)),dir (chart (repAt i b)))=out (i,b) := by
  decide +kernel

theorem labels (w : Wires q) :
    ∃ x y, ∀ i b, q (repAt i b)=name q i ∧ q (repAt i b+1)=name q (redirect x y (i,b)) := by
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,_,a19,_,a21,a22,a23,a24,a25,a26,a27,_,a29,_,a31,_,_,a34,a35,_,a37,a38,a39,a40,a41,a42,a43,a44,a45,_,a47,a48,a49,a50,_⟩ := w
  have eQ : ∃ x : Bool, ∀ y, q (repAt 16 false+1)=name q (redirect x y (16,false)) := by
    rcases a49 with d|d
    · exact ⟨false,fun _ => d⟩
    exact ⟨true,fun _ => d⟩
  have eM : ∃ y : Bool, ∀ x, q (repAt 12 false+1)=name q (redirect x y (12,false)) := by
    rcases a41 with d|d
    · exact ⟨false,fun _ => d⟩
    exact ⟨true,fun _ => d⟩
  obtain ⟨x,hx⟩ := eQ
  obtain ⟨y,hy⟩ := eM
  refine ⟨x,y,?_⟩
  intro i b
  match i,b with
  | 0,false => exact ⟨rfl,a17⟩
  | 0,true => exact ⟨a0,rfl⟩
  | 1,false => exact ⟨rfl,a19⟩
  | 1,true => exact ⟨a1,rfl⟩
  | 2,false => exact ⟨rfl,a21⟩
  | 2,true => exact ⟨a2,a22⟩
  | 3,false => exact ⟨rfl,a23⟩
  | 3,true => exact ⟨a3,a24⟩
  | 4,false => exact ⟨rfl,a25⟩
  | 4,true => exact ⟨a4,a26⟩
  | 5,false => exact ⟨rfl,a27⟩
  | 5,true => exact ⟨a5,rfl⟩
  | 6,false => exact ⟨rfl,a29⟩
  | 6,true => exact ⟨a6,rfl⟩
  | 7,false => exact ⟨rfl,a31⟩
  | 7,true => exact ⟨a7,rfl⟩
  | 8,false => exact ⟨rfl,rfl⟩
  | 8,true => exact ⟨a8,a34⟩
  | 9,false => exact ⟨rfl,a35⟩
  | 9,true => exact ⟨a9,rfl⟩
  | 10,false => exact ⟨rfl,a37⟩
  | 10,true => exact ⟨a10,a38⟩
  | 11,false => exact ⟨rfl,a39⟩
  | 11,true => exact ⟨a11,a40⟩
  | 12,false => exact ⟨rfl,hy x⟩
  | 12,true => exact ⟨a12,a42⟩
  | 13,false => exact ⟨rfl,a43⟩
  | 13,true => exact ⟨a13,a44⟩
  | 14,false => exact ⟨rfl,a45⟩
  | 14,true => exact ⟨a14,rfl⟩
  | 15,false => exact ⟨rfl,a47⟩
  | 15,true => exact ⟨a15,a48⟩
  | 16,false => exact ⟨rfl,hx y⟩
  | 16,true => exact ⟨a16,a50⟩
  | ⟨_+17,_⟩,_ => omega

theorem readOff (h : Atlas M q chart) (w : Wires q) :
    ∃ x y, ∀ i b, act M (name q i) b = some (send (name q ∘ redirect x y) (i,b)) := by
  obtain ⟨x,y,v⟩ := labels w
  refine ⟨x,y,?_⟩
  intro i b
  obtain ⟨le,a,c⟩ := representative i b
  have r := h.read (repAt i b) le
  rw [a,(v i b).1,(v i b).2] at r
  rw [r]
  unfold send
  rw [←c]
  rfl

theorem recover (h : Atlas M q chart) (w : Wires q) :
    ∃ f, Fits M f := by
  obtain ⟨x,y,e⟩ := readOff h w
  refine ⟨name q ∘ redirect x y,?_⟩
  intro p b hpb
  have v : ∀ a c, seen a c=true →
      (a=(16,false) ∨ a=(12,false)) → c=true := by decide +kernel
  have g := works x y p b (v _ _ hpb)
  rw [action] at g
  change act M (name q (redirect x y p)) b=_
  rw [e]
  exact congrArg (fun t => t.map (mapped (name q))) g

end TM17.Next.Orbit
#print axioms TM17.Next.Orbit.representative
#print axioms TM17.Next.Orbit.labels
#print axioms TM17.Next.Orbit.recover
