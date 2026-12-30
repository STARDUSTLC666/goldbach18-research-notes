import GoldbachInverse

/-!
# Exact reduction of U4 to a single nonnegative combination of tests

GlobalExact.exact_global proves the equivalence without extra hypotheses.
The uniform existence of the required coefficients remains open.
-/

/-!
# A finite alternative with nonnegative coefficients
-/
namespace GlobalDual
open Finset
open scoped Classical Pointwise
noncomputable section

variable {ι : Type} [Fintype ι]

def below (S : Set (ι → ℝ)) := {x : ι → ℝ | ∃ z ∈ S, ∀ i, x i < z i}

theorem opened (S : Set (ι → ℝ)) : IsOpen (below S) := by
  have he : below S = ⋃ z ∈ S, ⋂ i, {x : ι → ℝ | x i < z i} := by ext; simp [below]
  rw [he]
  exact isOpen_iUnion fun z => isOpen_iUnion fun _ => isOpen_iInter_of_finite
    fun i => isOpen_lt (continuous_apply i) continuous_const

omit [Fintype ι] in
theorem convex {S : Set (ι → ℝ)} (h : Convex ℝ S) : Convex ℝ (below S) := by
  rintro x ⟨u,hu,hx⟩ y ⟨v,hv,hy⟩ a b ha hb hab
  refine ⟨a • u + b • v,h hu hv ha hb hab,fun i => ?_⟩
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rcases eq_or_lt_of_le ha with he|hl
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hx i).le ha)
      (mul_lt_mul_of_pos_left (hy i) (by linarith))
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hx i) hl)
    (mul_le_mul_of_nonneg_left (hy i).le hb)

theorem nonpos {a b : ℝ} (h : ∀ t : ℝ, 0 < t → a < t*b) : a ≤ 0 := by
  by_contra! ha
  have hb : 0 < b := by linarith [h 1 one_pos]
  have hh := h (a/b) (by positivity)
  rw [div_mul_cancel₀ _ hb.ne'] at hh
  exact (lt_irrefl _ hh)

theorem separate {S : Set (ι → ℝ)} (hs : S.Nonempty) (h : Convex ℝ S)
    (hn : ∀ x ∈ S, ¬ ∀ i, 0 < x i) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∃ i, 0 < w i) ∧
      ∀ x ∈ S, ∑ i, w i*x i ≤ 0 := by
  have hd : (0 : ι → ℝ) ∉ below S := fun ⟨z,hz,hv⟩ => hn z hz hv
  obtain ⟨f,hf⟩ := geometric_hahn_banach_open_point (convex h) (opened _) hd
  rw [map_zero] at hf
  let w := fun i : ι => f (Pi.single i 1)
  have formula (x : ι → ℝ) : ∑ i, w i*x i = f x := by
    have he : ∑ i, x i • (Pi.single i 1 : ι → ℝ) = x := by
      refine Eq.trans (sum_congr rfl ?_) (univ_sum_single x)
      intro i _
      ext j
      by_cases h : j = i <;> simp [h]
    conv_rhs => rw [← he, map_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]
  obtain ⟨u,hu⟩ := hs
  have hp (i : ι) : 0 ≤ w i := by
    have hm : -w i ≤ 0 := by
      apply nonpos (b:= -f (u-1))
      intro t ht
      have hh : t • (u-1) - (Pi.single i 1 : ι → ℝ) ∈ (t • below S) := by
        refine ⟨u-1-t⁻¹ • (Pi.single i 1 : ι → ℝ),⟨u,hu,?_⟩,?_⟩
        · intro j
          simp only [Pi.sub_apply,Pi.one_apply,Pi.smul_apply,smul_eq_mul]
          have he : 0 ≤ (Pi.single i 1 : ι → ℝ) j := by
            by_cases he : j = i <;> simp [he]
          linarith [mul_nonneg (inv_pos.mpr ht).le he]
        · dsimp only; rw [smul_sub,smul_inv_smul₀ ht.ne']
      obtain ⟨v,hv,he⟩ := hh
      have ha : f (t • v) < 0 := by rw [map_smul,smul_eq_mul]; exact mul_neg_of_pos_of_neg ht (hf _ hv)
      dsimp only at he
      rw [he,map_sub,map_smul,smul_eq_mul] at ha
      unfold w
      linarith
    exact neg_nonpos.mp hm
  refine ⟨w,hp,?_,?_⟩
  · by_contra! hz
    have he : w = 0 := funext fun i => le_antisymm (hz i) (hp i)
    have hh := hf (u-1) ⟨u,hu,fun i => by simp⟩
    rw [← formula,he] at hh
    simp at hh
  intro x hx
  rw [formula]
  apply nonpos (b:= f 1)
  intro t ht
  have hh := hf (x-t • (1 : ι → ℝ)) ⟨x,hx,fun i => by simpa using ht⟩
  rwa [map_sub,map_smul,smul_eq_mul,sub_neg] at hh

end
end GlobalDual

/-!
# Independent choices on complementary pairs. The midpoint is forbidden.
-/
namespace GlobalPairs
open Finset
open scoped Classical
noncomputable section

def slots (N : ℕ) := (range N).filter fun i => 1 ≤ i ∧ 2*i < N
def low (f : ℕ → ℝ) (i : ℕ) := if 1 < i then f i else 0
def high (N : ℕ) (f : ℕ → ℝ) (i : ℕ) := f (N-i)
def select (N : ℕ) (X Y : Finset ℕ) :=
  (X.filter fun i => 1 < i) ∪ Y.image (fun i => N-i)
def admissible (N : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ Ioo 1 N ∧ ∀ x ∈ S, ∀ y ∈ S, x+y ≠ N

theorem slot {N i : ℕ} (h : i ∈ slots N) : 1 ≤ i ∧ 2*i < N := (mem_filter.mp h).2

theorem realize {N : ℕ} (hn : 4 ≤ N) {X Y : Finset ℕ}
    (hx : X ⊆ slots N) (hy : Y ⊆ slots N) (hd : Disjoint X Y) :
    admissible N (select N X Y) ∧ ∀ f : ℕ → ℝ,
      ∑ n ∈ select N X Y, f n = (∑ i ∈ X, low f i) + ∑ i ∈ Y, high N f i := by
  have hl (i : ℕ) (hi : i ∈ X) := slot (hx hi)
  have hr (i : ℕ) (hi : i ∈ Y) := slot (hy hi)
  have hsep : Disjoint (X.filter fun i => 1 < i) (Y.image fun i => N-i) := by
    refine disjoint_left.mpr ?_
    intro i hi hh
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hh
    have := hl _ (mem_filter.mp hi).1
    have := hr j hj
    omega
  have hinj : Set.InjOn (fun i => N-i) (↑Y : Set ℕ) := by
    intro i hi j hj he
    have := hr i hi
    have := hr j hj
    dsimp at he
    omega
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i hi
    apply mem_Ioo.mpr
    rcases mem_union.mp hi with h|h
    · obtain ⟨hm,hg⟩ := mem_filter.mp h
      have := hl i hm
      omega
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    have := hr j hj
    omega
  · intro i hi j hj he
    rcases mem_union.mp hi with h|h <;> rcases mem_union.mp hj with h'|h'
    · have := hl i (mem_filter.mp h).1
      have := hl j (mem_filter.mp h').1
      omega
    · obtain ⟨k,hk,rfl⟩ := mem_image.mp h'
      have := hr k hk
      exact disjoint_left.mp hd (mem_filter.mp h).1 ((show k=i by omega) ▸ hk)
    · obtain ⟨k,hk,rfl⟩ := mem_image.mp h
      have := hr k hk
      exact disjoint_left.mp hd (mem_filter.mp h').1 ((show k=j by omega) ▸ hk)
    · obtain ⟨k,hk,rfl⟩ := mem_image.mp h
      obtain ⟨l,hl',rfl⟩ := mem_image.mp h'
      have := hr k hk
      have := hr l hl'
      omega
  · intro f
    rw [select,sum_union hsep,sum_filter,sum_image hinj]
    rfl

theorem encode {N : ℕ} {S : Finset ℕ} (hs : admissible N S) :
    ∃ X ⊆ slots N, ∃ Y ⊆ slots N, Disjoint X Y ∧ select N X Y = S := by
  let X := (slots N).filter fun i => i ∈ S
  let Y := (slots N).filter fun i => N-i ∈ S
  refine ⟨X,filter_subset _ _,Y,filter_subset _ _,?_,?_⟩
  · refine disjoint_left.mpr ?_
    intro i hi hj
    have := slot (mem_filter.mp hi).1
    exact hs.2 _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2 (by omega)
  ext i
  constructor
  · intro h
    rcases mem_union.mp h with h|h
    · exact (mem_filter.mp (mem_filter.mp h).1).2
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hj).2
  intro hi
  obtain ⟨hl,hu⟩ := mem_Ioo.mp (hs.1 hi)
  have := hs.2 i hi i hi
  rcases lt_or_ge (2*i) N with hh|hh
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_range.mpr hu,by omega⟩,hi⟩,hl⟩)
  have he : N-(N-i)=i := by omega
  exact mem_union_right _ (mem_image.mpr ⟨N-i,mem_filter.mpr
    ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩,by rwa [he]⟩,he⟩)

def peak (N : ℕ) (f : ℕ → ℝ) :=
  ∑ i ∈ slots N, max 0 (max (low f i) (high N f i))

theorem maximum {N : ℕ} (hn : 4 ≤ N) (f : ℕ → ℝ) :
    ∃ S, admissible N S ∧ (∑ i ∈ S, f i) = peak N f := by
  let l := fun i => 0 ≤ low f i ∧ high N f i ≤ low f i
  let r := fun i => 0 ≤ high N f i ∧ low f i < high N f i
  let X := (slots N).filter l
  let Y := (slots N).filter r
  have hd : Disjoint X Y :=
    disjoint_left.mpr fun _ hi hj => (mem_filter.mp hj).2.2.not_ge (mem_filter.mp hi).2.2
  obtain ⟨hs,he⟩ := realize hn (X:=X) (Y:=Y) (filter_subset _ _) (filter_subset _ _) hd
  refine ⟨_,hs,?_⟩
  rw [he,peak]
  unfold X Y
  rw [sum_filter,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> grind

theorem le_peak {N : ℕ} (hn : 4 ≤ N) {S : Finset ℕ} (hs : admissible N S) (f : ℕ → ℝ) :
    ∑ i ∈ S, f i ≤ peak N f := by
  obtain ⟨X,hx,Y,hy,hd,rfl⟩ := encode hs
  rw [(realize hn hx hy hd).2,peak]
  have h (U : Finset ℕ) (hu : U ⊆ slots N) (g : ℕ → ℝ) :
      (∑ i ∈ U, g i) = ∑ i ∈ slots N, if i ∈ U then g i else 0 := by
    rw [sum_ite_mem,inter_eq_right.mpr hu]
  rw [h X hx,h Y hy,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have : i ∈ X → i ∉ Y := fun h => disjoint_left.mp hd h
  split_ifs <;> grind

end
end GlobalPairs

/-!
# Joint rounding on all complementary pairs
-/
namespace GlobalRound
open Finset Real GlobalPairs RoundWeights
open scoped Classical
noncomputable section

def mix (a b : ℕ → ℝ) : Prop :=
  ∀ i, 0 ≤ a i ∧ 0 ≤ b i ∧ a i + b i ≤ 1

def value (N : ℕ) (a b f : ℕ → ℝ) :=
  ∑ i ∈ slots N, (a i * low f i + b i * high N f i)

def conditional (a b : ℕ → ℝ) (i : ℕ) := b i / (1-a i)
def delta (N : ℕ) (c f : ℕ → ℝ) (i : ℕ) := (low f i - c i*high N f i)/2

theorem cond {a b : ℕ → ℝ} (h : mix a b) (i : ℕ) :
    conditional a b i ∈ Set.Icc (0:ℝ) 1 ∧ (1-a i)*conditional a b i = b i := by
  obtain ⟨h₁,h₂,h₃⟩ := h i
  unfold conditional
  rcases eq_or_lt_of_le (by linarith : 0 ≤ 1-a i) with he|he
  · have hb : b i = 0 := by linarith
    simp [hb]
  exact ⟨⟨div_nonneg h₂ he.le,(div_le_iff₀ he).mpr (by linarith)⟩,mul_div_cancel₀ _ he.ne'⟩

theorem delta_le {f c : ℕ → ℝ} (hf : ∀ i, |f i| ≤ 1)
    (hc : ∀ i, c i ∈ Set.Icc (0:ℝ) 1) (N i : ℕ) :
    |delta N c f i| ≤ 1 := by
  have hl : |low f i| ≤ 1 := by unfold low; split; exact hf _; simp
  have hr : |c i * high N f i| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg (hc i).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hc i).2).trans (hf _)
  rw [delta,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [abs_sub (low f i) (c i * high N f i)]

theorem jointly {N : ℕ} (hn : 4 ≤ N) (hl : 2 ≤ Real.log N)
    (I : Finset (ℕ → ℝ)) (hi : ∀ f ∈ I, ∀ i, |f i| ≤ 1)
    (hc : (I.card:ℝ) ≤ 8 * (N:ℝ)^2) {a b : ℕ → ℝ} (h : mix a b) :
    ∃ S, admissible N S ∧ ∀ f ∈ I, (∑ n ∈ S, f n) - value N a b f ≤
      18 * Real.sqrt N * Real.log N := by
  let c := conditional a b
  have hc' (i : ℕ) : c i ∈ Set.Icc (0:ℝ) 1 := (cond h i).1
  have ha (i : ℕ) : a i ∈ Set.Icc (0:ℝ) 1 := by
    obtain ⟨h₁,h₂,h₃⟩ := h i
    exact ⟨h₁,by linarith⟩
  have hs : (slots N).card ≤ N := (card_filter_le _ _).trans_eq (card_range _)
  have hN : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have h₁ (v : ℕ → ℝ) (hv : v ∈ I.image (delta N c)) (i : ℕ) : |v i| ≤ 1 := by
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hv
    exact delta_le (hi f hf) hc' N i
  have h₂ (v : ℕ → ℝ) (hv : v ∈ I.image (high N)) (i : ℕ) : |v i| ≤ 1 := by
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hv
    exact hi f hf _
  obtain ⟨X,hx,hu⟩ := rounding hN hl _ h₁ ((Nat.cast_le.mpr card_image_le).trans hc) a ha _ hs
  obtain ⟨Y,hy,hv⟩ := rounding hN hl _ h₂ ((Nat.cast_le.mpr card_image_le).trans hc)
    c hc' (slots N \ X) ((card_le_card sdiff_subset).trans hs)
  have hd : Disjoint X Y := disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp (hy h₂)).2 h₁
  obtain ⟨hS,he⟩ := GlobalPairs.realize hn hx (hy.trans sdiff_subset) hd
  refine ⟨_,hS,?_⟩
  intro f hf
  have hd₁ := hu _ (mem_image_of_mem _ hf)
  have hd₂ := hv _ (mem_image_of_mem _ hf)
  have h₃ : value N a b f = 2*(∑ i ∈ slots N, a i * delta N c f i) +
      ∑ i ∈ slots N, c i * high N f i := by
    rw [value,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have hb : (1-a i)*c i = b i := (cond h i).2
    unfold delta
    rw [← hb]
    ring
  have h₄ : 2*(∑ i ∈ X, delta N c f i) =
      (∑ i ∈ X, low f i) - ∑ i ∈ X, c i * high N f i := by
    rw [mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by unfold delta; ring
  have h₅ := sum_sdiff (f:=fun i => c i * high N f i) hx
  rw [he,h₃]
  linarith only [hd₁,hd₂,h₄,h₅]

end
end GlobalRound

/-!
# A single combination of real tests, with an explicit sum of local maxima
-/
namespace GlobalCertificate
open Finset GlobalRound GlobalPairs
open scoped Classical
noncomputable section
variable {ι : Type} [Fintype ι]

def combined (w : ι → ℝ) (F : ι → ℕ → ℝ) (n : ℕ) := - ∑ j, w j * F j n

def witness (N : ℕ) (F : ι → ℕ → ℝ) (T : ι → ℝ) : Prop :=
  ∃ w : ι → ℝ, (∀ j, 0 ≤ w j) ∧ (∃ j, 0 < w j) ∧
    (∑ j, w j * T j) + peak N (combined w F) ≤ 0

def imageSet (N : ℕ) (F : ι → ℕ → ℝ) (T : ι → ℝ) :=
  {z : ι → ℝ | ∃ a b, mix a b ∧ ∀ j, z j = T j - value N a b (F j)}

theorem sum_id (S : Finset ℕ) (w : ι → ℝ) (F : ι → ℕ → ℝ) (T : ι → ℝ) :
    (∑ j, w j * (T j - ∑ n ∈ S, F j n)) =
      (∑ j, w j * T j) + ∑ n ∈ S, combined w F n := by
  simp only [mul_sub,sum_sub_distrib,combined,sum_neg_distrib,mul_sum]
  rw [sum_comm (s:=S),sub_eq_add_neg]

theorem sound {N : ℕ} (hn : 4 ≤ N) {F : ι → ℕ → ℝ} {T : ι → ℝ}
    (h : witness N F T) {S : Finset ℕ} (hs : admissible N S) :
    ¬ ∀ j, (∑ n ∈ S, F j n) < T j := by
  rintro he
  obtain ⟨w,hp,⟨i,hi⟩,hw⟩ := h
  have hh : 0 < ∑ j, w j * (T j - ∑ n ∈ S, F j n) := by
    refine lt_of_lt_of_le (mul_pos hi (sub_pos.mpr (he i))) ?_
    exact single_le_sum (f:=fun j => w j * (T j - ∑ n ∈ S, F j n))
      (fun j _ => mul_nonneg (hp j) (sub_pos.mpr (he j)).le) (mem_univ _)
  rw [sum_id] at hh
  linarith only [hh,hw,le_peak hn hs (combined w F)]

omit [Fintype ι] in
theorem convex (N : ℕ) (F : ι → ℕ → ℝ) (T : ι → ℝ) : Convex ℝ (imageSet N F T) := by
  rintro x ⟨a,b,h₁,hx⟩ y ⟨c,d,h₂,hy⟩ s t hs ht hst
  refine ⟨fun i => s*a i+t*c i,fun i => s*b i+t*d i,?_,?_⟩
  · intro i
    obtain ⟨ha,hb,hab⟩ := h₁ i
    obtain ⟨hc,hd,hcd⟩ := h₂ i
    refine ⟨by positivity,by positivity,?_⟩
    linarith only [hst,mul_le_mul_of_nonneg_left hab hs,mul_le_mul_of_nonneg_left hcd ht]
  intro j
  have he : value N (fun i => s*a i+t*c i) (fun i => s*b i+t*d i) (F j) =
      s*value N a b (F j) + t*value N c d (F j) := by
    unfold value
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hx,hy,he]
  linarith only [congrArg (fun u => u * T j) hst]

omit [Fintype ι] in
theorem member {N : ℕ} (hn : 4 ≤ N) (F : ι → ℕ → ℝ) (T : ι → ℝ)
    {S : Finset ℕ} (hs : admissible N S) :
    (fun j => T j - ∑ n ∈ S, F j n) ∈ imageSet N F T := by
  obtain ⟨X,hx,Y,hy,hd,rfl⟩ := encode hs
  refine ⟨fun i => if i ∈ X then 1 else 0,fun i => if i ∈ Y then 1 else 0,?_,?_⟩
  · intro i
    have : i ∈ X → i ∉ Y := fun h => disjoint_left.mp hd h
    dsimp only
    split_ifs <;> norm_num
    grind
  intro j
  dsimp only
  rw [(GlobalPairs.realize hn hx hy hd).2,value,sum_add_distrib]
  simp only [ite_mul,one_mul,zero_mul,sum_ite_mem,inter_eq_right.mpr hx,inter_eq_right.mpr hy]

theorem complete {N : ℕ} (hn : 4 ≤ N) (F : ι → ℕ → ℝ) (T : ι → ℝ)
    (h : ∀ a b, mix a b → ¬ ∀ j, value N a b (F j) < T j) :
    witness N F T := by
  have hs : (imageSet N F T).Nonempty :=
    ⟨_,member hn F T (S:=∅) (by simp [admissible])⟩
  have he : ∀ z ∈ imageSet N F T, ¬ ∀ i, 0 < z i := by
    rintro z ⟨a,b,hm,hz⟩ hh
    exact h a b hm (fun i => sub_pos.mp ((hz i) ▸ hh i))
  obtain ⟨w,hp,hq,hw⟩ := GlobalDual.separate hs (convex N F T) he
  obtain ⟨S,hS,hv⟩ := maximum hn (combined w F)
  refine ⟨w,hp,hq,?_⟩
  rw [← hv,← sum_id]
  exact hw _ (member hn F T hS)

end
end GlobalCertificate

/-!
# Altering the size within the family of sets avoiding complementary pairs
-/
namespace GlobalRepair
open Filter Finset GlobalPairs SwapAveraging
open scoped Classical
noncomputable section

theorem enough : ∀ᶠ N : ℕ in atTop, 2*(original N).card + 3 < N := by
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [ht.eventually PrimeBand.pi_bounds,
    (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 16),
    ht.eventually (eventually_gt_atTop 8)] with N hp hl hn
  change 16 ≤ Real.log N at hl
  change 8 < (N:ℝ) at hn
  have sub : original N ⊆ PrimeBand.primes N := by
    intro p h
    obtain ⟨hi,hp'⟩ := mem_filter.mp h
    exact (PrimeBand.mem_primes (Nat.cast_nonneg N)).mpr
      ⟨Nat.cast_le.mpr (mem_Ioo.mp hi).2.le,hp'⟩
  have he := (Nat.cast_le.mpr (card_le_card sub)).trans hp.2
  have hu := (le_div_iff₀ (show 0 < Real.log N by linarith)).mp he
  have hv : 2*((original N).card:ℝ) + 3 < N := by
    nlinarith only [hu,hn,mul_le_mul_of_nonneg_left hl
      (Nat.cast_nonneg (α:=ℝ) (original N).card)]
  exact_mod_cast hv

theorem extend {N : ℕ} {S : Finset ℕ} (hs : admissible N S)
    (h : 2*S.card + 3 < N) : ∃ T, admissible N T ∧ T.card = S.card + 1 ∧ S ⊆ T := by
  let B := (S ∪ S.image (fun i => N-i)) ∪ {N/2}
  have hb : B.card ≤ 2*S.card + 1 := by
    apply (card_union_le _ _).trans
    rw [card_singleton,two_mul]
    exact Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)) _
  have he : ¬ (Ioo 1 N ⊆ B) := by
    intro he
    have hh := card_le_card he
    rw [Nat.card_Ioo] at hh
    omega
  obtain ⟨n,hn,hb'⟩ := not_subset.mp he
  simp only [B,mem_union,mem_singleton,not_or] at hb'
  obtain ⟨⟨ha,hc⟩,hd⟩ := hb'
  have hh (i : ℕ) (hi : i ∈ S) : n+i ≠ N := by
    intro e
    exact hc (mem_image.mpr ⟨i,hi,by omega⟩)
  refine ⟨insert n S,⟨insert_subset hn hs.1,?_⟩,card_insert_of_notMem ha,subset_insert _ _⟩
  intro i hi j hj
  rcases mem_insert.mp hi with rfl|hi₀ <;> rcases mem_insert.mp hj with rfl|hj
  · omega
  · exact hh _ hj
  · rw [add_comm]
    exact hh _ hi₀
  · exact hs.2 _ hi₀ _ hj

theorem fixsize {N : ℕ} {S : Finset ℕ} (hs : admissible N S)
    {k : ℕ} (hk : 2*k + 3 < N) :
    ∃ T, admissible N T ∧ T.card = k ∧ (S ⊆ T ∨ T ⊆ S) := by
  rcases le_total k S.card with h|h
  · obtain ⟨T,ht,he⟩ := exists_subset_card_eq h
    exact ⟨T,⟨ht.trans hs.1,fun i hi j hj => hs.2 i (ht hi) j (ht hj)⟩,he,Or.inr ht⟩
  suffices ∃ T, admissible N T ∧ T.card = k ∧ S ⊆ T by
    obtain ⟨T,ht,he,hh⟩ := this
    exact ⟨T,ht,he,Or.inl hh⟩
  induction k,h using Nat.le_induction with
  | base => exact ⟨S,hs,rfl,Subset.rfl⟩
  | succ k _ ih =>
    obtain ⟨T,ht,he,hh⟩ := ih (by omega)
    obtain ⟨U,hu,hg,hu'⟩ := extend ht (by omega)
    exact ⟨U,hu,by omega,hh.trans hu'⟩

theorem difference {S T : Finset ℕ} (h : S ⊆ T) {f : ℕ → ℝ}
    (hf : ∀ i, |f i| ≤ 1) :
    |(∑ i ∈ T, f i) - ∑ i ∈ S, f i| ≤ (T.card:ℝ) - S.card := by
  rw [← sum_sdiff_eq_sub h]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => hf i)).trans ?_)
  rw [sum_const,nsmul_eq_mul,mul_one,card_sdiff_of_subset h,Nat.cast_sub (card_le_card h)]

theorem change_le {S T : Finset ℕ} (h : S ⊆ T ∨ T ⊆ S) {f : ℕ → ℝ}
    (hf : ∀ i, |f i| ≤ 1) :
    (∑ i ∈ T, f i) - ∑ i ∈ S, f i ≤ |(S.card:ℝ) - T.card| := by
  refine (le_abs_self _).trans ?_
  rcases h with h|h
  · rw [abs_sub_comm (S.card:ℝ)]
    exact (difference h hf).trans (le_abs_self _)
  rw [abs_sub_comm]
  exact (difference h hf).trans (le_abs_self _)

end
end GlobalRepair

/-!
# Exact passage between the selected set and two disjoint changes
-/
namespace GlobalChanges
open Finset GlobalPairs SwapAveraging
open scoped Classical
noncomputable section

def bad (n : ℕ) : ℝ := if n.Prime then 0 else -1

theorem bad_le (i : ℕ) : |bad i| ≤ 1 := by
  unfold bad
  split <;> simp

theorem bad_sum {N : ℕ} {S : Finset ℕ} (hs : admissible N S) :
    ∑ i ∈ S, bad i = - ((S \ original N).card:ℝ) := by
  have he : S.filter (fun i => ¬ i.Prime) = S \ original N := by
    ext i
    simp only [mem_filter,mem_sdiff,original]
    exact ⟨fun h => ⟨h.1,fun hh => h.2 hh.2⟩,
      fun h => ⟨h.1,fun hh => h.2 ⟨hs.1 h.1,hh⟩⟩⟩
  have h : (∑ i ∈ S, bad i) = ∑ _i ∈ S.filter (fun i => ¬ i.Prime), (-1:ℝ) := by
    rw [sum_filter]
    exact sum_congr rfl fun i _ => by simp [bad,ite_not]
  rw [h,he]
  simp

theorem balance {N : ℕ} {S : Finset ℕ} (he : S.card = (original N).card) :
    (original N \ S).card = (S \ original N).card := by
  have a := card_sdiff_add_card_inter (original N) S
  have b := card_sdiff_add_card_inter S (original N)
  rw [inter_comm] at a
  omega

theorem get_shape {N : ℕ} {S : Finset ℕ} (hs : admissible N S)
    (he : S.card = (original N).card) : Shape N (original N \ S) (S \ original N) := by
  refine ⟨?_,?_,balance he,?_⟩
  · intro p hp
    obtain ⟨hm,hp⟩ := mem_filter.mp (mem_sdiff.mp hp).1
    exact ⟨hp,(mem_Ioo.mp hm).2⟩
  · intro a ha
    obtain ⟨hm,hp⟩ := mem_sdiff.mp ha
    exact ⟨(mem_Ioo.mp (hs.1 hm)).1,(mem_Ioo.mp (hs.1 hm)).2,
      fun h => hp (mem_filter.mpr ⟨hs.1 hm,h⟩)⟩
  have hid : (original N \ (original N \ S)) ∪ (S \ original N) = S := by
    ext i
    simp only [mem_union,mem_sdiff]
    tauto
  dsimp only
  rw [hid]
  exact hs.2

theorem recover {N : ℕ} {D A : Finset ℕ} (hs : Shape N D A) :
    ∃ S, admissible N S ∧ original N \ S = D ∧ S \ original N = A ∧
      S.card = (original N).card := by
  let S := (original N \ D) ∪ A
  have hd {i : ℕ} (h : i ∈ D) : i ∈ original N := by
    obtain ⟨hp,hl⟩ := hs.1 i h
    exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨hp.one_lt,hl⟩,hp⟩
  have ha {i : ℕ} (h : i ∈ A) : i ∉ original N :=
    fun hh => (hs.2.1 i h).2.2 (mem_filter.mp hh).2
  have h₁ : original N \ S = D := by
    ext i
    simp only [S,mem_sdiff,mem_union]
    exact ⟨fun h => Classical.byContradiction fun hh => h.2 (Or.inl ⟨h.1,hh⟩),
      fun h => ⟨hd h,fun hh => hh.elim (fun ht => ht.2 h) (fun ht => ha ht (hd h))⟩⟩
  have h₂ : S \ original N = A := by
    ext i
    simp only [S,mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_left (fun hh => h.2 hh.1),fun h => ⟨Or.inr h,ha h⟩⟩
  refine ⟨S,⟨?_,hs.2.2.2⟩,h₁,h₂,?_⟩
  · intro i hi
    rcases mem_union.mp hi with h|h
    · exact (mem_filter.mp (mem_sdiff.mp h).1).1
    exact mem_Ioo.mpr ⟨(hs.2.1 i h).1,(hs.2.1 i h).2.1⟩
  have a := card_sdiff_add_card_inter (original N) S
  have b := card_sdiff_add_card_inter S (original N)
  rw [inter_comm,h₁,hs.2.2.1] at a
  rw [h₂] at b
  exact b.symm.trans a

end
end GlobalChanges

/-!
# Real tests for the complete range of moduli in U4
-/
namespace GlobalRows
open Finset Real GlobalChanges GlobalPairs GlobalRound GlobalRepair
  RoundTests SwapAveraging CharacterTransfer SemiprimeReduction ResidueSwap
open scoped Classical
noncomputable section

def Q (N : ℕ) := ⌊Real.sqrt N⌋₊
abbrev Index (N : ℕ) := Option ↥(rows (Q N))
def feature (N : ℕ) : Index N → ℕ → ℝ
  | none => bad
  | some i => i.val

def target (N : ℕ) (B H : ℝ) : Index N → ℝ
  | none => -H
  | some i => B + ∑ n ∈ original N, i.val n

theorem count_le {N : ℕ} (hn : 4 ≤ N) :
    ((insert bad (rows (Q N))).card:ℝ) ≤ 8 * (N:ℝ)^2 := by
  have hn' : 4 ≤ (N:ℝ) := by exact_mod_cast hn
  have hq : 1 ≤ (Q N:ℝ) := by
    have : 1 ≤ Q N := (Nat.le_floor_iff (Real.sqrt_nonneg _)).mpr
      (by push_cast; exact Real.le_sqrt_of_sq_le (by linarith))
    exact_mod_cast this
  have hh : (Q N:ℝ)^2 ≤ N := (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.floor_le (Real.sqrt_nonneg (N:ℝ))) 2).trans_eq (Real.sq_sqrt (Nat.cast_nonneg _))
  have hu : ((insert bad (rows (Q N))).card:ℝ) ≤ (rows (Q N)).card + (1:ℝ) :=
    by exact_mod_cast card_insert_le bad (rows (Q N))
  nlinarith only [size hq,hh,hu,hn']

def small (N : ℕ) (S : Finset ℕ) (B : ℝ) : Prop :=
  ∀ f ∈ rows (Q N), (∑ n ∈ S, f n) - ∑ n ∈ original N, f n ≤ B

theorem size_le {N : ℕ} {S : Finset ℕ} {B : ℝ} (h : small N S B) :
    |(S.card:ℝ) - (original N).card| ≤ B := by
  have hf : (fun _ : ℕ => (1:ℂ)) ∈ family (Q N) := mem_insert_self _ _
  have hh (v : ℕ → ℝ) (hv : v ∈ signs (fun _ => 1)) := h v (mem_biUnion.mpr ⟨_,hf,hv⟩)
  have h₁ := hh (fun _ => 1) (by simp [signs,funext_iff])
  have h₂ := hh (fun _ => -1) (by simp [signs,funext_iff])
  simp only [sum_const,nsmul_eq_mul,mul_one,mul_neg] at h₁ h₂
  exact abs_le.mpr ⟨by linarith only [h₂],h₁⟩

theorem test_le {N : ℕ} {S : Finset ℕ} {B : ℝ} (h : small N S B)
    {C : ℝ} (hc : 2*B ≤ tolerance C N) :
    Tests C N (original N \ S) (S \ original N) := by
  intro q _ χ hq
  have hf := contains ((Nat.le_floor_iff (Real.sqrt_nonneg _)).mpr hq) χ
  let f (x : ℕ) := χ (x : ZMod q)
  have hh (v : ℕ → ℝ) (hv : v ∈ signs f) := h v (mem_biUnion.mpr ⟨_,hf,hv⟩)
  have h₁ := hh (fun x => (f x).re) (by simp [signs])
  have h₂ := hh (fun x => -(f x).re) (by simp [signs])
  have h₃ := hh (fun x => (f x).im) (by simp [signs])
  have h₄ := hh (fun x => -(f x).im) (by simp [signs])
  simp only [sum_neg_distrib] at h₂ h₄
  unfold test
  rw [sum_sdiff_sub_sum_sdiff]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re,Complex.sub_im,Complex.re_sum,Complex.im_sum]
  refine (add_le_add (abs_le.mpr ⟨?_,h₁⟩) (abs_le.mpr ⟨?_,h₃⟩)).trans (by linarith)
  · dsimp [f] at h₂
    linarith only [h₂]
  · dsimp [f] at h₄
    linarith only [h₄]

theorem of_test {N : ℕ} {S : Finset ℕ} {C : ℝ}
    (he : S.card = (original N).card) (ht : Tests C N (original N \ S) (S \ original N))
    (hc : 0 ≤ tolerance C N) : small N S (tolerance C N) := by
  have key (f : ℕ → ℂ) (hf : f ∈ family (Q N)) :
      ‖(∑ n ∈ S, f n) - ∑ n ∈ original N, f n‖ ≤ tolerance C N := by
    rcases mem_insert.mp hf with rfl|hh
    · simpa [he] using hc
    obtain ⟨q,hq,hf'⟩ := mem_biUnion.mp hh
    have : NeZero q := ⟨Nat.ne_of_gt (mem_Icc.mp hq).1⟩
    rw [testsAt,dite_eq_left (inferInstance : NeZero q)] at hf'
    obtain ⟨χ,_,rfl⟩ := mem_image.mp hf'
    have hv := ht q χ ((Nat.le_floor_iff (Real.sqrt_nonneg _)).mp (mem_Icc.mp hq).2)
    unfold test at hv
    rwa [sum_sdiff_sub_sum_sdiff] at hv
  intro v hv
  obtain ⟨f,hf,h⟩ := mem_biUnion.mp hv
  have hr := (Complex.abs_re_le_norm _).trans (key f hf)
  have hi := (Complex.abs_im_le_norm _).trans (key f hf)
  simp only [Complex.sub_re,Complex.sub_im,Complex.re_sum,Complex.im_sum,abs_le] at hr hi
  simp only [signs,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact hr.2
  · rw [sum_neg_distrib,sum_neg_distrib]; linarith only [hr.1]
  · exact hi.2
  rw [sum_neg_distrib,sum_neg_distrib]; linarith only [hi.1]

end
end GlobalRows

/-!
# From fractional choices to actual swaps, and the converse obstruction
-/
namespace GlobalBridge
open Finset Real GlobalChanges GlobalPairs GlobalRound GlobalRepair GlobalRows
  RoundTests SwapAveraging CharacterTransfer SemiprimeReduction ResidueSwap GlobalCertificate
open scoped Classical
noncomputable section

def loss (N : ℕ) := 18 * Real.sqrt N * Real.log N

theorem realize_swap {N : ℕ} (hn : 4 ≤ N) (hl : 2 ≤ Real.log N)
    (hp : 2*(original N).card + 3 < N)
    {B C H : ℝ} (hc : 4*(B + loss N) ≤ tolerance C N)
    {a b : ℕ → ℝ} (hm : mix a b)
    (h : ∀ j, value N a b (feature N j) < target N B H j) :
    ∃ D A, Shape N D A ∧ Tests C N D A ∧ H - B - 2*loss N < D.card := by
  have hbd (f : ℕ → ℝ) (hf : f ∈ insert bad (rows (Q N))) (i : ℕ) : |f i| ≤ 1 := by
    rcases mem_insert.mp hf with rfl|h'
    · exact bad_le i
    exact rows_bounded _ _ h' i
  obtain ⟨S,hs,hS⟩ := jointly hn hl _ hbd (count_le hn) hm
  have ht (j : Index N) : (∑ n ∈ S, feature N j n) < target N B H j + loss N := by
    have hf : feature N j ∈ insert bad (rows (Q N)) := by
      cases j with
      | none => exact mem_insert_self _ _
      | some i => exact mem_insert_of_mem i.property
    unfold loss
    linarith only [hS _ hf,h j]
  have hs₁ : small N S (B + loss N) := by
    intro f hf
    have hh := ht (some ⟨f,hf⟩)
    simp only [feature,target] at hh
    linarith only [hh]
  obtain ⟨T,hT,he,hsub⟩ := fixsize hs hp
  have hdiff (f : ℕ → ℝ) (hf : ∀ i, |f i| ≤ 1) :
      (∑ n ∈ T, f n) - ∑ n ∈ S, f n ≤ B + loss N := by
    refine (change_le hsub hf).trans ?_
    rw [he]
    exact size_le hs₁
  have ht₁ : small N T (2*(B + loss N)) := by
    intro f hf
    linarith only [hs₁ _ hf,hdiff f (rows_bounded _ _ hf)]
  refine ⟨_,_,get_shape hT he,test_le ht₁ (by linarith only [hc]),?_⟩
  have hh := ht none
  simp only [feature,target] at hh
  rw [balance he,← neg_lt_neg_iff,← bad_sum hT]
  linarith only [hh,hdiff _ bad_le]

theorem bound_swap {N : ℕ} (hn : 4 ≤ N) {B C H : ℝ}
    (hc : 0 ≤ tolerance C N) (hb : tolerance C N < B)
    (hw : witness N (feature N) (target N B H)) {D A : Finset ℕ}
    (hs : Shape N D A) (ht : Tests C N D A) : (D.card:ℝ) ≤ H := by
  obtain ⟨S,hS,rfl,rfl,he⟩ := recover hs
  by_contra! hh
  apply sound hn hw hS
  intro j
  cases j with
  | none =>
    simp only [feature,target,bad_sum hS,neg_lt_neg_iff]
    rwa [← balance he]
  | some i =>
    simp only [feature,target]
    linarith only [of_test he ht hc _ i.property,hb]

end
end GlobalBridge

/-!
# An equivalent global inequality with no quantification over swaps
-/
namespace GlobalExact
open Filter Finset Real GlobalBridge GlobalCertificate GlobalRows GlobalRepair
  TwistStock TwistLevels SemiprimeReduction PairedAsymptotic SwapAveraging
open scoped Classical
noncomputable section

def Claim : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∃ M : ℝ, 0 < M ∧ ∀ᶠ N : ℕ in atTop, Even N →
    witness N (feature N) (target N (2*tolerance C N) (M*scale N))

theorem required (h : Published) : Claim := by
  intro C _
  obtain ⟨c,hc⟩ := exists_nat_gt C
  obtain ⟨M,H,hM,_,hh⟩ := h ((c+11:ℕ):ℝ) (by positivity)
  refine ⟨M+1,by linarith,?_⟩
  filter_upwards [estimates c,enough,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop H)]
    with N ht hp hn
  intro he
  obtain ⟨hl,_,_,_,hm,_,he',_,hf⟩ := ht
  have hn' : 4 ≤ N := by omega
  have hl' : 2 ≤ Real.log N := (show (2:ℝ) ≤ 64 by norm_num).trans hl
  have hu : tolerance C N ≤ err N (c+10) := by
    unfold tolerance err root L
    rw [← Real.rpow_natCast]
    have hc' : C ≤ ((c+10:ℕ):ℝ) := by push_cast; linarith
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) hc')
      (Real.sqrt_nonneg _)
  have hv : loss N ≤ 2*err N (c+10) := by
    unfold loss
    unfold RoundTests.margin at hm
    linarith only [hm,mul_nonneg (Real.sqrt_nonneg N) (show 0 ≤ Real.log N by linarith)]
  have hz : 0 ≤ err N (c+10) := by unfold err root L; positivity
  have hc' : 4*(2*tolerance C N + loss N) ≤ tolerance ((c+11:ℕ):ℝ) N := by
    unfold tolerance
    rw [Real.rpow_natCast]
    change 4*(2*tolerance C N + loss N) ≤ err N (c+11)
    linarith only [hu,hv,hz,he']
  apply complete hn'
  intro a b ha hb
  obtain ⟨D,A,hs,ht,hd⟩ := realize_swap hn' hl' hp hc' ha hb
  have hs' := hh N D A he hn hs.1 hs.2.1 hs.2.2.1
    ((PrimitiveTests.shape_pair N D A).mpr hs.2.2.2) ht
  have hs'' : (D.card:ℝ) ≤ M * scale N := hs'.trans_eq (by unfold scale; ring)
  linarith only [hd,hs'',hu,hv,hz,hf]

theorem sufficient (h : Claim) : Published := by
  apply ExplicitCertificates.exact_free.mpr
  intro C hc
  obtain ⟨M,hM,hm⟩ := h C hc
  refine ⟨M,hM,?_⟩
  filter_upwards [hm,eventually_ge_atTop 4,grow.eventually (eventually_gt_atTop 0)]
    with N hw hn hl
  intro he D A hs ht
  have hp : 0 < tolerance C N := by
    have hn' : 0 < N := by omega
    change 0 < Real.log N at hl
    unfold tolerance
    positivity
  have hh := bound_swap hn hp.le (lt_two_mul_self hp) (hw he) hs ht
  exact (Nat.cast_le.mpr (card_le_card (show Restorable.free N D A ⊆ D from sdiff_subset))).trans hh

theorem exact_global : SemiprimeReduction.Published ↔ Claim :=
  ⟨required,sufficient⟩

end
end GlobalExact
