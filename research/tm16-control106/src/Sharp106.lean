import Player106
import Mathlib.Data.Fintype.Card
import Sweep106
import Colors106
/-! An actual sweep transcript on a finite tape with exactly 456 marks. -/
set_option autoImplicit false
set_option maxRecDepth 110000
set_option maxHeartbeats 180000000
namespace R106
def sweeping : Machine := fun s r =>
  let j := 2*s.val+(r ^^ bit 63966 s.val).toNat
  if j=26 then none else some (bit 3223323264 j,bit common j,idx (target j - 1))
def fill : ℕ := 259166395517185845178277714058216118843206971881647408846360614883786797484735283145659314426685701131485153298723666839664110236111326173079463863212601918707225386663637571659502577913805353903492217414580039163412733173547996239786105860781755934630413066665965928182562229739106265886902379298648625347937855456019812098666906048598499145184389262366501852714021814783126016080906520656805963957304951168
def painted : Bits := (List.range 1354).map (bit fill)
def marks : List ℤ := ((List.range 1354).filter (bit fill)).map Int.ofNat

theorem actual : scan sweeping [] painted 0 1433=true := by decide +kernel
theorem count : marks.length=456 := by decide +kernel

theorem support (x : ℤ) (h : cells [] painted x=true) : x ∈ marks := by
  cases x with
  | negSucc j => simp [cells] at h
  | ofNat j =>
    simp only [cells,painted,List.getD_eq_getElem?_getD,List.getElem?_map] at h
    by_cases l : j<1354
    · rw [List.getElem?_range l] at h
      exact List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr l,h⟩,rfl⟩
    · rw [List.getElem?_eq_none (show (List.range 1354).length≤j by simpa using l)] at h
      contradiction

theorem sizeLimit {x : Tape} {a : List ℤ} (s : ∀ i, x i=true → i∈a)
    {n : ℕ} (g : Many x n) : n≤a.length := by
  obtain ⟨f,inj,z⟩ := g
  have sub : (List.finRange n).map f ⊆ a := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact s _ (z j)
  have p := (List.Nodup.map inj (List.nodup_finRange n)).length_le_of_subset sub
  simpa using p

theorem neither (t : Control sweeping) : ¬ Normal t.log := by
  have c : t.log.dir 4=true := by
    have a : ∀ b, mv (sweeping (idx 2) b)=true := by decide +kernel
    exact a _
  have d : t.log.dir 0=true := by
    have a : ∀ b, mv (sweeping (idx 0) b)=true := by decide +kernel
    exact a _
  rintro (e|e)
  · have p : t.log.dir 4=false := (e 4 (by decide) (by decide)).trans (by decide)
    rw [c] at p;contradiction
  · have p : t.log.dir 0=false := (e 0 (by decide) (by decide)).trans (by decide)
    rw [d] at p;contradiction

theorem sharp : ∃ t : Control sweeping,
    ¬Normal t.log ∧ Many (t.tape 0) 456 ∧ ¬ Many (t.tape 0) 457 := by
  obtain ⟨t,g⟩ := plays actual
  refine ⟨t,neither t,?_,?_⟩
  · by_contra few
    exact neither t (sparse t.log few)
  · rw [g]
    intro over
    have l := sizeLimit support over
    rw [count] at l
    omega
end R106
#print axioms R106.sharp
