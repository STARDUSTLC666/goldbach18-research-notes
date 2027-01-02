import Decode106
/-! A normal transcript visits exactly fifteen positions. The first
visit to each of them fixes the visible initial tape, up to global
complement and reflection. -/
set_option autoImplicit false
set_option maxHeartbeats 95000000
set_option maxRecDepth 60000
namespace R106
def whereAt (j : ℕ) : ℤ := (j : ℤ)-4
def loc (i : ℕ) : ℤ := whereAt ((10436543238298766944578002871360721952761580558084069714240201467364555147142588760119803513685155874864308381303710100441256592961530218695632271147502545389132302536242086927302795142955731614220732012245261297795375964950796073845689256984303817238642823651550676248792888881489955351786724479149465791060694858170533013493507810813685277330014749038551554273656640120206145465778789784767794135904435100559206188413207663514893350135613287434855407068957986249254917963879514627893369852060432921848110216696221825623226050934611605133493955269877916149434092597128661578542314435982771734951835743950528329008166347036090973055826890819465711589759071514113221705796645051978426914726007941877359106121046626819034866961408293537611178057515075087580740803669379327647697246194134129691658492537467746846306648485564270794506185008151871539005245087122946201260101051177406789912934859251360087176227350130211522089204824419320567350707608706531416316598796492299102177670426124252968523475278326506921634806878560303602796192070925949831482995880864722729948657797279052931038937638049313841777665674329107526269962858109746592723291332081367973340816854392752538419054914953766619565251890096131016468307858442583826603847048955419853194642708622840716954802552089590773510019612124150676520238940583965428015248245915216737525084307762098461894747605331574016773729503891734317776690210912308558759234808812233133229591952220347995726417705527702671565258615100887548462504591640279559290428836603530024581032323584951878662602030531024580164201363559768009721709937221120149242878673515908917257832963833400288039680951399369319397698055429829100262180256553237704263470136660779156370720571152932794564334994473907796 >>> (4*i))%16)
def arrival (j : ℕ) := (20379614095860164764510176360352356498395621267836 >>> (11*j))%2048
def orient (rev : Bool) (x : ℤ) := if rev then -x else x
def walk (rev : Bool) := if rev then left else right
def initBit (a : Bool) (j : ℕ) := a ^^ (j==11 || j==13)
def Layout (x : ℤ → Bool) (a rev : Bool) :=
  ∀ j, j<15 → x (orient rev (whereAt j))=initBit a j

theorem route : loc 0=0 ∧ ∀ i : Fin 1433,
    loc (i.val+1)=loc i.val+sign (bit right (edge i.val)) ∧
    sign (bit left (edge i.val)) = -sign (bit right (edge i.val)) ∧
    bit full (edge i.val)=true := by decide +kernel

theorem mapOK : ∀ j : Fin 15,
    let n := arrival j.val
    n≤1433 ∧ loc n=whereAt j.val ∧ state n≠1 ∧ state n≠11 ∧
    (edge n%2==1)=(j.val==11 || j.val==13) ∧
    ∀ i : Fin n, loc i.val ≠ loc n := by decide +kernel

variable {u : Log} {rev : Bool}
theorem path (h : Agrees u full (walk rev)) (i : ℕ) (l : i≤1433) :
    u.pos i=orient rev (loc i) := by
  induction i with
  | zero => rw [u.origin,route.1];cases rev <;> rfl
  | succ i ih =>
    have g : loc (i+1)=loc i+sign (bit right (edge i)) ∧
        sign (bit left (edge i)) = -sign (bit right (edge i)) ∧
        bit full (edge i)=true := route.2 ⟨i,by omega⟩
    rw [u.step i (by omega),ih (by omega),h _ (small i) g.2.2,g.1]
    cases rev with
    | false => rfl
    | true =>
      change -loc i + sign (bit left (edge i)) = -(loc i + sign (bit right (edge i)))
      rw [g.2.1];omega

theorem initial (h : Agrees u full (walk rev)) :
    Layout (u.tape 0) (u.color 0) rev := by
  intro j l
  have a : arrival j≤1433 ∧ loc (arrival j)=whereAt j ∧
      state (arrival j)≠1 ∧ state (arrival j)≠11 ∧
      (edge (arrival j)%2==1)=(j==11 || j==13) ∧
      ∀ i : Fin (arrival j), loc i.val ≠ loc (arrival j) := mapOK ⟨j,l⟩
  obtain ⟨t,b,c,d,e,f⟩ := a
  have z : Fresh u (arrival j) := by
    intro i g w
    have n : loc i ≠ loc (arrival j) := f ⟨i,g⟩
    rw [path h _ t,path h _ (by omega)] at w
    cases rev <;> simp [orient] at w <;> exact n w.symm
  have r : Normal u := by cases rev <;> [exact Or.inl h;exact Or.inr h]
  have read := untouched t z
  rw [path h _ t,b,palette r _ (stateLt _),e] at read
  simpa [color,c,d,initBit] using read

theorem recover {m : Machine} (t : Control m) (few : ¬Many (t.tape 0) 456) :
    ∃ a b rev, m=model a b (walk rev) ∧ Layout (t.tape 0) a rev := by
  have h := sparse t.log few
  refine ⟨t.log.color 0,t.log.color 1,?_⟩
  rcases h with g|g
  · exact ⟨false,decode t.fits (.inl g) g,initial (rev:=false) g⟩
  · exact ⟨true,decode t.fits (.inr g) g,initial (rev:=true) g⟩
end R106
#print axioms R106.recover
