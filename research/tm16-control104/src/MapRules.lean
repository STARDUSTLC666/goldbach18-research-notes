import StreamSim
/-! A binary machine attempts to track the reference states via
a fixed map. Only its directions are prescribed, not its write bits. -/
set_option autoImplicit false
namespace QuickMap
open ZeroStart
def role (i : ℕ) := (1281810798628123035549273734959361439905505652137767335831175021900039306186361396828996035596247130256581408115947927766809881905833453071494164279157642940937663937775248082043580716337951806727329689050925877983517779346768 >>> (4*i))%16
def prev (i : ℕ) := (290917541896799174178870248721842039217244667542347271812026055945322356250436503358540287844562687016381711383477558470837820591216509496804215541505309021775566427034898135298452509884553250229321098858130677946771968276460665093906004766256033120999000561885668175052857196153826928891580477457381913407298097489500939239488993499575555486249413906039071907846801781458603908383855222687241555888784991897531842359550311709581623671653200458363372968808116550490500223077176379329654636936671478773434 >>> (9*i))%512
def place (i : ℕ) := (21688948644189947374467442551466347186697398123037574583473860167413199642547156388420581218447293842421645407016672640152347377927588620096041569061937848827762985487170800308967799024192369485073841688911089598107754702893512748975857568055591530822811885793750372392060920932808203411062161413511684109354898582184513968478130781652440 >>> (6*i))%64
def move (i : ℕ) := (95020704415955327292958220614802449105957262340994769858 >>> (1*i))%2
def read0 (i : ℕ) := (6890197272716197967629256048184810966288651031185204876 >>> (1*i))%2
def ink0 (i : ℕ) := (56738160175326643480441169292986576833089164674741587119 >>> (1*i))%2
def direction (i : ℕ) := move i == 1
def label (q : ℕ) : Fin 16 := ⟨q%16,by omega⟩

structure Case where
  S : Type
  machine : Rules S
  f : Fin 16 → S
  bit : ℕ → Bool
  steps : ∀ i, i<186 →
    machine (f (label (role i))) (bit (prev i)) =
      some (bit i,direction i,f (label (role (i+1))))

variable (c : Case)

def eq (a b : ℕ) := c.f (label a)=c.f (label b)
def link (i j : ℕ) (d : Bool) := c.bit i = (c.bit j ^^ d)

theorem refl (i : ℕ) : eq c i i := rfl
theorem rev (i j : ℕ) (a : eq c i j) : eq c j i := Eq.symm a
theorem chain (i j k : ℕ) (a : eq c i j) (b : eq c j k) : eq c i k := Eq.trans a b
theorem br (i : ℕ) : link c i i false := by simp [link]
theorem bv (i j : ℕ) (d : Bool) (a : link c i j d) : link c j i d := by
  unfold link at *
  rw [a]
  cases d <;> simp
theorem bc (i j k : ℕ) (a b : Bool) (u : link c i j a) (v : link c j k b) :
    link c i k (a ^^ b) := by
  unfold link at *
  rw [u,v]
  cases a <;> cases b <;> simp

def same (i j : ℕ) := eq c (role i) (role j)
def pair (i j : ℕ) := decide (i<186 ∧ j<186)
theorem step (i j : ℕ) (l : pair i j=true) (a : same c i j) (u : link c (prev i) (prev j) false) :
    link c i j false ∧ direction i=direction j ∧ eq c (role (i+1)) (role (j+1)) := by
  obtain ⟨x,y⟩ := of_decide_eq_true l
  have s := c.steps i x
  unfold same eq at a
  simp [link] at u
  rw [a,u,c.steps j y] at s
  simpa [link,eq] using s.symm

theorem follow (i j : ℕ) (l : pair i j=true) (a : same c i j)
    (u : link c (prev i) (prev j) false) : eq c (role (i+1)) (role (j+1)) :=
  (step c i j l a u).2.2
theorem copied (i j : ℕ) (l : pair i j=true) (a : same c i j)
    (u : link c (prev i) (prev j) false) : link c i j false :=
  (step c i j l a u).1

theorem flip (i j : ℕ) (h : ¬link c i j false) : link c i j true := by
  unfold link at *
  cases hi : c.bit i <;> cases hj : c.bit j <;> simp_all
theorem dir (i j : ℕ) (l : pair i j=true) (d : (direction i != direction j)=true)
    (a : same c i j) : link c (prev i) (prev j) true := by
  apply flip
  intro u
  have e := (step c i j l a u).2.1
  simp [e] at d
theorem separate (i j : ℕ) (l : pair i j=true) (a : same c i j)
    (b : ¬eq c (role (i+1)) (role (j+1))) : link c (prev i) (prev j) true :=
  flip c _ _ fun u => b (follow c i j l a u)
theorem impossible (i j : ℕ) (a : link c i j false) (b : link c i j true) : False := by
  simp [link] at a b
  rw [a] at b
  cases e : c.bit j <;> simp [e] at b
theorem output (i j : ℕ) (l : pair i j=true) (a : same c i j)
    (b : link c i j true) : link c (prev i) (prev j) true :=
  flip c _ _ fun u => impossible c i j (copied c i j l a u) b
theorem rvNot (i j : ℕ) (ne : ¬eq c i j) : ¬eq c j i := fun e => ne (rev c j i e)

theorem clash (i j : ℕ) (ne : ¬eq c i j) (e : eq c i j) : False := ne e
end QuickMap
